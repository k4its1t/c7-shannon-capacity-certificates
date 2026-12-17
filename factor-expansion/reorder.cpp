// Exact single-row search with a fixed multiset of factor sizes.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using Integer = __int128_t;
using Word = std::uint64_t;
using Row = std::vector<int>;

struct Profile {
    Integer total = 1;
    Integer signed_total = 1;

    Profile operator*(const Profile& other) const {
        return {total * other.total, signed_total * other.signed_total};
    }

    Integer outside() const { return (total - signed_total) / 2; }
};

struct Factor {
    int group, even, odd;
    Profile profile() const { return {even + odd, even - odd}; }
};

std::string digits(Integer n) {
    if (n == 0) return "0";
    std::string s;
    while (n > 0) {
        s.push_back('0' + n % 10);
        n /= 10;
    }
    std::reverse(s.begin(), s.end());
    return s;
}

struct Suffix {
    int available = 0;
    Profile profile;
    bool known = false;
};

struct Block {
    int offset;
    Word mask;
};

class Search {
public:
    Search(int width, int groups, std::vector<Factor> factors,
           std::vector<std::vector<int>> near, const std::vector<Row>& rows)
        : width_(width), groups_(groups), factors_(std::move(factors)), near_(std::move(near)),
          rows_(rows), blocks_((rows.size() + 63) / 64), choices_(groups), caps_(groups),
          places_(groups), conflicts_(width, std::vector(factors_.size(), std::vector<Word>(blocks_))),
          forced_((1 << width) * (1 << groups) * blocks_, ~Word(0)),
          order_(width), trial_(width), alive_(width + 1) {
        if (width <= 0 || width > 9 || groups <= 0 || groups > 6 || rows.empty())
            throw std::runtime_error("input outside the supported dimensions");
        for (int g = 0, place = 1; g < groups_; ++g, place *= 10) places_[g] = place;
        suffix_.resize(10 * places_.back());
        suffix_[0].known = true;
        for (std::size_t a = 0; a < factors_.size(); ++a) {
            const Factor& f = factors_[a];
            auto& cap = caps_.at(f.group);
            cap.group = f.group;
            cap.even = std::max(cap.even, f.even);
            cap.odd = std::max(cap.odd, f.odd);
            if (is_dominated(a)) continue;
            choices_[f.group].push_back(a);
        }
        for (auto& group : choices_) {
            if (group.empty()) throw std::runtime_error("empty factor-size class");
            std::stable_sort(group.begin(), group.end(), [&](int a, int b) {
                return factors_[a].even + factors_[a].odd > factors_[b].even + factors_[b].odd;
            });
        }
        for (std::size_t i = 0; i < rows_.size(); ++i) {
            for (int c = 0; c < width_; ++c) {
                for (std::size_t a = 0; a < factors_.size(); ++a) {
                    if (near_[a][rows_[i][c]]) conflicts_[c][a][i / 64] |= Word(1) << (i % 64);
                }
            }
        }
        for (int c = 0; c < width_; ++c) {
            for (int include = 1; include < (1 << groups_); ++include) {
                Word* dst = forced_mask(1 << c, include);
                for (int g = 0; g < groups_; ++g) {
                    if (!(include & (1 << g))) continue;
                    for (int a : choices_[g]) {
                        for (int block = 0; block < blocks_; ++block)
                            dst[block] &= conflicts_[c][a][block];
                    }
                }
            }
        }
        for (unsigned columns = 1; columns < (1U << width_); ++columns) {
            unsigned bit = columns & -columns;
            if (columns == bit) continue;
            for (int include = 1; include < (1 << groups_); ++include) {
                Word* dst = forced_mask(columns, include);
                const Word* a = forced_mask(bit, include);
                const Word* b = forced_mask(columns - bit, include);
                for (int block = 0; block < blocks_; ++block) dst[block] = a[block] & b[block];
            }
        }
        for (auto& list : alive_) list.reserve(blocks_);
    }

    Integer outside(const Row& row) const {
        Profile p;
        for (int a : row) p = p * factors_[a].profile();
        return p.outside();
    }

    Row best(std::size_t i) {
        const Row& row = rows_[i];
        best_.clear();
        floor_ = outside(row);
        int sizes = 0;
        for (int a : row) sizes += places_[factors_[a].group];
        if (suffix(sizes).profile.outside() <= floor_) return best_;
        std::iota(order_.begin(), order_.end(), 0);
        Row conflict_counts(width_);
        for (int c = 0; c < width_; ++c) {
            for (Word word : conflicts_[c][row[c]]) conflict_counts[c] += std::popcount(word);
        }
        std::stable_sort(order_.begin(), order_.end(), [&](int a, int b) {
            return conflict_counts[a] < conflict_counts[b];
        });
        alive_[0].clear();
        for (int b = 0; b < blocks_; ++b) {
            int remaining = rows_.size() - 64 * b;
            Word mask = (remaining < 64) ? (Word(1) << remaining) - 1 : ~Word(0);
            if (static_cast<int>(i / 64) == b) mask ^= Word(1) << (i % 64);
            if (mask != 0) alive_[0].push_back({b, mask});
        }
        visit(0, (1U << width_) - 1, sizes, {});
        return best_;
    }

    std::uint64_t visited() const { return visited_; }

private:
    bool is_dominated(int a) const {
        const Factor& candidate = factors_[a];
        for (std::size_t b = 0; b < factors_.size(); ++b) {
            const Factor& other = factors_[b];
            if (static_cast<int>(b) == a || candidate.group != other.group ||
                candidate.even > other.even || candidate.odd > other.odd) continue;
            bool subset = true;
            bool strict = candidate.even < other.even || candidate.odd < other.odd;
            for (std::size_t z = 0; z < factors_.size(); ++z) {
                subset = subset && (near_[b][z] <= near_[a][z]);
                strict = strict || (near_[b][z] < near_[a][z]);
            }
            if (subset && (strict || static_cast<int>(b) < a)) return true;
        }
        return false;
    }

    Word* forced_mask(unsigned columns, int sizes) {
        return forced_.data() + (columns * (1 << groups_) + sizes) * blocks_;
    }

    const Suffix& suffix(int sizes) {
        auto& s = suffix_[sizes];
        if (!s.known) {
            int first = -1;
            for (int g = 0; g < groups_; ++g) {
                if ((sizes / places_[g]) % 10) {
                    s.available |= 1 << g;
                    if (first == -1) first = g;
                }
            }
            s.profile = caps_[first].profile() * suffix(sizes - places_[first]).profile;
            s.known = true;
        }
        return s;
    }

    void visit(int depth, unsigned columns, int sizes, Profile profile) {
        ++visited_;
        if (columns == 0) {
            floor_ = profile.outside();
            best_ = trial_;
            return;
        }
        int col = order_[depth];
        unsigned next_columns = columns ^ (1U << col);
        const auto& parent = alive_[depth];
        auto& next = alive_[depth + 1];
        unsigned available = suffix(sizes).available;
        while (available) {
            int g = std::countr_zero(available);
            available &= available - 1;
            int rest = sizes - places_[g];
            const Suffix& rem = suffix(rest);
            if ((profile * caps_[g].profile() * rem.profile).outside() <= floor_) continue;
            const Word* forced = forced_mask(next_columns, rem.available);
            for (int a : choices_[g]) {
                Profile advanced = profile * factors_[a].profile();
                if ((advanced * rem.profile).outside() <= floor_) continue;
                next.clear();
                bool feasible = true;
                for (Block b : parent) {
                    Word m = b.mask & conflicts_[col][a][b.offset];
                    if (m & forced[b.offset]) {
                        feasible = false;
                        break;
                    }
                    if (m) next.push_back({b.offset, m});
                }
                if (!feasible) continue;
                trial_[col] = a;
                visit(depth + 1, next_columns, rest, advanced);
            }
        }
    }

    int width_, groups_;
    std::vector<Factor> factors_;
    std::vector<std::vector<int>> near_;
    const std::vector<Row>& rows_;
    int blocks_;
    std::vector<Row> choices_;
    std::vector<Factor> caps_;
    Row places_;
    std::vector<std::vector<std::vector<Word>>> conflicts_;
    std::vector<Word> forced_;
    std::vector<Suffix> suffix_;
    Row order_, trial_, best_;
    std::vector<std::vector<Block>> alive_;
    Integer floor_ = 0;
    std::uint64_t visited_ = 0;
};

int main(int argc, char** argv) {
    int width, n, atoms, groups;
    if (!(std::cin >> width >> n >> atoms >> groups) || width < 1 || width > 9 ||
        n < 1 || atoms < 1 || groups < 1 || groups > 6) return 1;
    std::vector<Factor> factors(atoms);
    for (auto& f : factors) std::cin >> f.group >> f.even >> f.odd;
    std::vector<std::vector<int>> near(atoms, Row(atoms));
    for (auto& list : near) for (int& c : list) std::cin >> c;
    std::vector<Row> rows(n, Row(width));
    for (Row& row : rows) for (int& a : row) std::cin >> a;
    if (!std::cin) return 1;

    int first = argc == 3 ? std::stoi(argv[1]) : 0;
    int last = argc == 3 ? std::stoi(argv[2]) : n;
    if (first < 0 || last > n || first >= last) return 1;
    Search search(width, groups, factors, near, rows);
    int proposals = 0;
    for (int i = first; i < last; ++i) {
        Row found = search.best(i);
        if (!found.empty()) {
            ++proposals;
            std::cout << i << ' ' << digits(search.outside(found) - search.outside(rows[i]));
            for (int a : found) std::cout << ' ' << a;
            std::cout << std::endl;
        }
        if (n > 5000 && (i + 1 - first) % 1000 == 0)
            std::cerr << '[' << first << ',' << (i + 1) << ") " << search.visited()
                      << " nodes, " << proposals << " proposals\n";
    }
    std::cerr << "complete [" << first << ',' << last << "), " << search.visited()
              << " nodes, " << proposals << " proposals\n";
}

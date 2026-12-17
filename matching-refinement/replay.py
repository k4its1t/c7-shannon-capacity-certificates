"""Reconstruct the certificate from the hash-pinned archive, then cross-check it."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile

if not __debug__:
    raise RuntimeError('Run with assertions enabled')
ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import trees
import optimality

SOURCE = 'https://raw.githubusercontent.com/nazeeh111/open-mathematics/'
PROBLEM = '/problems/40-shannon-capacity-c7/'
PIN = '6c45933cdcd97435cec65e444d8c1407e79f3bcc'
DIGEST = '7367a0b61e505ea2af883dca5caeb26f3a0d6b8135247cc1bdbdf863414781df'


def stage(folder, supplied):
    dest = folder / 'inner.tar.gz'
    if supplied is None and (ROOT / dest.name).is_file():
        supplied = ROOT / dest.name
    if supplied:
        dest.write_bytes(supplied.read_bytes())
    else:
        subprocess.run(['curl', '-fsSL', '--retry', '3', '-o', dest,
                        SOURCE + PIN + PROBLEM + 'matching/arxiv.tar.gz'], check=True)
    if sha256(dest.read_bytes()).hexdigest() != DIGEST:
        raise ValueError('Unexpected input digest for inner.tar.gz')
    with tarfile.open(dest) as archive:
        archive.extractall(folder, filter='data')


def updated(joint, frames, rules, words, layouts):
    import raw
    edge, seed = frames[1]
    out = joint.copy()
    for layout, seq in layouts.items():
        active = [(k, tree) for k, tree in zip(layout, seq, strict=True) if k <= 9]
        assert all((k >= 19) == (tree is None) for k, tree in zip(layout, seq, strict=True))
        widths, shapes = zip(*active)
        bins = trees.primary_frames(seed, rules, {widths: shapes})[widths]
        entries = iter(bins.values())
        tables = {i: frames[k] if k >= 19 else (edge, next(entries))
                  for i, k in enumerate(layout)}
        positions = tuple(tables)
        out[layout] = raw.list_books(tables, words, {positions})[positions]
    return out


def primary(folder, emit, controls):
    anc = folder / 'anc'
    sys.path.insert(0, str(anc / 'matching'))
    import bilateral as bi
    from matching import check
    plan = json.loads((anc / 'matching' / 'inner-plan.json').read_bytes())
    previous = plan['numerator']
    assert previous == 3258851873685 * 10**18
    doc = bi.inputs()
    _, _, frames, grammar, marks, sides = bi.prepare(doc, True)
    edits = json.loads((anc / 'matching' / 'slots.json').read_bytes())
    specs, need = bi.decode(plan)
    assert tuple(map(tuple, doc['scheme']['rows'])) == bi.LINKS
    chosen = bi.closed_tables(doc, plan)
    active = {w for w in need if len(w) > 1}
    need.update(w for j, w in chosen.values())
    aux = doc['auxiliary']
    frames = bi.private(aux, frames, plan['private'])
    joint = bi.codebooks(doc, frames, sides, need)
    value = bi.substitute(grammar, chosen, joint)
    left = bi.blocks(doc, grammar, marks, edits, specs, plan['left'], True, plan['order'], value)
    right = bi.blocks(doc, grammar, marks, edits, specs, plan['tags'], False, value=value)
    words = {3: aux['rowsets']['3'],
             4: ['ZVAB' if x == 'NVAB' else x for x in aux['rowsets']['4']]}
    rules = trees.normalized_rules(aux)
    edges, seed = frames[1]
    assert len(edges) == 46
    trees.certify_edges(edges, rules)
    trees.certify_menus(frames, words)
    original = {w: [trees.original(k) if k <= 9 else None for k in w] for w in active}
    assert updated(joint, frames, rules, words, original) == joint
    if controls:
        print('published control', flush=True)
        original_totals = bi.prove_tables(plan, bi.evaluate(left, right, joint, plan))
        assert original_totals == json.loads((anc / 'matching' / 'inner-totals.json').read_bytes())
        for name, record in json.loads((ROOT / 'controls.json').read_bytes()).items():
            print('control', name, record['numerator'], flush=True)
            assert set(record) <= {'numerator', 'x', 'u', 'trees'}
            control = {**plan, **record}
            bi.decode(control)
            control_terms = joint
            if name == 'uniform':
                uniform = {w: [record['trees'].get(str(k)) for k in w] for w in active}
                control_terms = updated(joint, frames, rules, words, uniform)
            assert all(control_terms[w] == joint[w] for _, w in chosen.values())
            bi.prove_tables(control, bi.evaluate(left, right, control_terms, control))
    witness = json.loads((ROOT / 'witness.json').read_bytes())
    for key in ('numerator', 'x', 'u'):
        plan[key] = witness[key]
    assert plan['numerator'] == 3258851881535 * 10**18
    assert plan['numerator']**100 > previous**100 + (10**30)**100
    bi.decode(plan)
    changes = {tuple(map(int, key.split(','))): seq for key, seq in witness['layouts'].items()}
    assert changes.keys() <= active and len(changes) == 32
    layouts = {**original, **changes}
    terms = updated(joint, frames, rules, words, layouts)
    assert all(terms[w] == joint[w] for _, w in chosen.values())
    assert sum(terms[w] != joint[w] for w in active) == 32
    print('physical lists including internal', len(terms), 'role classes', sum(map(len, terms.values())))
    vectors = bi.evaluate(left, right, terms, plan)
    multipliers, basis = bi.rebalance(vectors, plan)
    totals = check.prove(vectors, multipliers, plan, bi.TYPES, degree=6, parameters=basis)
    assert len(vectors) == 297 and min(totals['gains']) == 14949469837811286818519326
    stored = {**totals, 'total': hex(totals['total'])}
    for key in ('basis', 'demand'):
        stored[key] = [hex(v) for v in totals[key]]
    print('total SHA-256', sha256(stored['total'].encode()).hexdigest(), flush=True)
    (folder / 'totals.json').write_text(json.dumps(stored))
    if emit:
        from lean_export import generate
        generate(emit, vectors, multipliers, plan, totals, bi.TYPES)
    optimality.verify(left, right, terms, plan, multipliers, frames, rules, layouts, words, totals)


def second(folder):
    anc = folder / 'anc'
    scanners = [folder / name for name in ('allpairs', 'bilateral')]
    for binary in scanners:
        source = anc / 'audit' / (binary.name + '.c')
        subprocess.run(['cc', '-O3', '-std=c11', source, '-o', binary], check=True)
    subprocess.run([sys.executable, '-IB', ROOT / 'independent.py', *scanners, anc,
                    folder / 'totals.json'], check=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--archive', type=Path, help='path to the pinned inner.tar.gz')
    p.add_argument('--controls', action='store_true', help='also replay all three controls')
    p.add_argument('--emit-lean', type=Path, help='write the concrete balance and gain checks')
    args = p.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        stage(folder, args.archive)
        primary(folder, args.emit_lean, args.controls)
        second(folder)
    print('PASS both replays at 3.258851881535')


if __name__ == '__main__':
    main()

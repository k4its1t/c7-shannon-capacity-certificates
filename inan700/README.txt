七环 700 维证书 · 基于 Emirhan Inan 构造的进一步改进
2026-11-26

结果
Inan 的公开整数给出 M_Inan^(1/700) = 3.258840587664197635…。
本包的 360 位整数 M 满足
    3.258840599986701525 < M^(1/700) < 3.258840599986701526。
两个构造的维数均为 700，所以 M > M_Inan 即可证明严格提升。
主张限定于此公开基准。尚无新构造的全局最优性证明。

一、独立使用本包
  python3 -B verify.py
Python 3.9+，仅用标准库。脚本从五维坐标计算原子独立集、邻域和冲突关系；
检查每个修订后的乘积矩形都与其余矩形分离；用奇偶计数重算每个侧码本；
重算原始和新终端整数以及四个消融结果的十进制区间。此快速验证从已发表的
十维与十五维码本参数出发。这些继承参数及新增中性码本的来源见下述完整重放。
输出样例在 verify.log，完整整数和稀疏改动见 data/witness.json。

二、用另一套算法重放几何计算
  git clone https://github.com/emirhaninan/shannon-capacity-c7.git inan
  git -C inan checkout --detach a710d89afaf32cf1dd85c3b0c7cff556f1f49afb
  python3 -u -B replay_geometry.py inan
这一步需要 Python 3.11+ 和 NumPy。它首先运行原作者发布的独立验证器，读取 BPZ
原始坐标和 Inan 的交换数据，再从图上直接分类新的十五维中性码本。对于每个新侧码本，
它用分块矩阵检查矩形之间的分离性，通过四态递推重算 j 和 q，最后通过上游另写的
终端实现组合出新整数。检查在内存中完成。geometry.log 保存了成功重放的记录。

三、Lean 4 验证
  cd lean
  lake build
  lake env lean Audit.lean
版本 4.8.0，无 Mathlib 依赖。BookData.lean 用基数 16 编码每个矩形的因子索引，
Certificate.lean 检查五维基底、因子独立性、矩形间分离、邻域计数、BPZ 标签分离、
终端整数和严格不等式。大型有限检查采用 native_decide，依赖 Lean 的本机求值机制。
strictly_better 只需内核化简。Lean 使用上游已认证的 J+ 和 J15 的数对，高维构造
与信道容量之间的解释使用 Gao、Tandon 和 BPZ 的乘积定理。build-and-axioms.txt
保存了干净构建与逻辑依赖的输出。
Python 命令 python3 -B make_inputs.py 从原始标签和稀疏见证再生 BookData.lean。

四、重做发现阶段
  python3 -B search.py --output reproduced.json
建议 Python 3.10+。search.py 构造单列允许替代的五维顶点集。在小候选图上用按连通分量
分解的带权独立集搜索，在大候选图上尝试一换一、一换二和组合交换，并将候选打包成互相
兼容的矩形。data/torus-picks.json 是有限平移及带符号坐标置换搜索保留的提议参数；
每个提议会重新从点集计算。verify.py 与 Lean 均不读取这些搜索提议。search.log 保存
了用发布版程序还原五个侧码本和最终整数的记录。原始精确整数是比较标准。

五、论文与来源
paper/paper.tex 为英文论文源文件，用 pdflatex 连续编译两次即可。
pr-search.json 保存了公开 GitHub 登记的针对性检索。复核的两组库内检索都命中 #398。
检索与程序重放不能替代独立审稿，也不能排除未检索到的文献。
Inan 的先行工作包括平坦标签码、J+ 的 272 次交换、更深的递归和 700 维外层构造。
本工作的改动是同一标签在不同矩形出现时允许采用不同的五维独立集，并只对首条分支
作指定的中性码本替换。两种改动的各自贡献已单独核算。

公开基准 https://github.com/teorth/optimizationproblems/pull/398
数据发行 https://doi.org/10.5281/zenodo.24517880
异质乘积 https://arxiv.org/html/2608.30273v1
七族规则 https://arxiv.org/abs/2607.29681
原始 BPZ 五维数据来自 aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65。
data/construction.json 与 data/inan-original.txt 转存自 Inan 的上述固定版本。
data/base_c7.json 是 Inan 随附的 BPZ 基底。原始许可与归属见 data/LICENSE、
data/BPZ-LICENSE 和 data/NOTICE。

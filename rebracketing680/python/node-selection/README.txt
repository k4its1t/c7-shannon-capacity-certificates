C7 节点选择实验与有限最优性证书
2026-11-25  /  Python 3.9+  /  标准库

归档同时包含构造搜索、固定训练／测试协议、逐候选的精确结果，以及限定候选库的最优性证明。配套英文短文第 3 节给出证明。中文研究报告另附。

复现数据分析和有限证明
在解压后的目录执行以下命令。脚本会覆盖目录中的同名结果文件。
  python3 -B benchmark.py
  python3 -B optimize.py
  python3 -B global_proof.py

benchmark.py 在 36 个训练构造上拟合岭回归，在 48 个预先指定的留出构造上评估，并单列已知的开发构造。cases.csv 共 2,635 行数据，包含训练、测试、开发各自的 31 个非恒等编辑。benchmark.json 给出每棵树的结果。uniform 是不放回均匀排序的解析期望；局部主码大小对所有候选恒定，随机破平时等于 uniform。aux 表示按局部辅助码的相对增长排序。tangent 表示精确整数一阶评分。所有方法在计算指标时都用精确终端码字数判定。耗费的终端整数验证次数与计算总时间是不同指标。脚本不需要机器学习框架或网络。

optimize.py 完全枚举共享赋值的 16,384 种情形，并在四个位置可独立选择时寻找一个可行解。其初步区间法未闭合，记录于 optimization.json。随后 global_proof.py 使用独立于该初步剪枝的有理区间和逐位置多线性恒等式，检查全部 2^56 种赋值的唯一最优性。global-certificate.json 的最终直接比较次数为 16；剪去的状态均有严格界。它与枚举程序共用 selection.py 中的计数函数。数学边界与公用实现的依赖见短文。

从五维基础数据重算
  git clone https://github.com/gomyway/c9-shannon-c7-lower-bound-certificate.git upstream
  git -C upstream checkout --detach b5d6c2c2c981f89f5c62f3db9d26dab045464f81
  python3 -B extract.py upstream rebuilt-library.json
  python3 -c "import json; assert json.load(open('library.json'))==json.load(open('rebuilt-library.json'))"
  python3 -B replay_winner.py upstream

extract.py 校验基线、检查器及上游核心依赖文件哈希，重算五维基础条件与各左因子的邻域参数，从公开构造导出 library.json。replay_winner.py 直接用上游的算术实现复核 winner-certificate.json 所述的四位置见证，与 selection.py 使用不同的终端计数实现，但共享基础数据、构造定理和上游几何实现。winner-replay.log 为本次实跑的输出。此步骤重算有限集合，速度取决于机器。

候选的编号与范围
每个位置的赋值按 g0,g1,g3,g5,g7 排列。0 表示该节点的原选择。其余选项先枚举中性分支，再枚举 H 和 V，顺序由 library.json 定义。同一节点具有相同参数的选项合并。最优为四个位置均选 (0,0,0,1,0)；g5 的第 1 号选项对应 (X10,J+,J+)。固定其余结构，31 种单节点编辑仅 g5-1 优于参考值。顶层 S3b、K4a、内嵌左因子的构造和基元库都是最优性陈述的条件。

文件
  protocol.txt                 在生成本轮标签之前写定的划分、排序与指标
  extract.py / extraction.log  原始几何库的导出与实跑记录
  library.json / selection.py  有限码本与组合规则、通用算术
  benchmark.py / benchmark.json / cases.csv  训练、测试及逐候选结果
  optimize.py / optimization.json           16,384 种共享赋值与可行见证
  global_proof.py / global-certificate.json 完整的 2^56 有限最优性认证
  replay_winner.py / winner-certificate.json / winner-replay.log  上游验证
  research-report.html         中文报告可编辑文本，浏览器中可阅读

文献与固定上游
  Ravi Tandon, Theorem 1 and Proposition 1, https://arxiv.org/html/2608.30273v1
  P. Buys, S. Polak, J. Zuiddam, https://arxiv.org/abs/2607.29681
  Leo Tang, https://github.com/gomyway/c9-shannon-c7-lower-bound-certificate/tree/b5d6c2c2c981f89f5c62f3db9d26dab045464f81

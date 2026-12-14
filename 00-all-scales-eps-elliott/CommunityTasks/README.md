# Elliott 与 EPS · 社区任务复现

[任务台入口清单](TASKS.md) 中 18 项均获上游验收。17 项源码哈希与当前快照相符，可独立构建。EpsOai007FiniteResidueLaw 的独立入口未见于快照，因此未列入本审计。[上游源码](SOURCES.md) · [GRH 模块署名](Migrated/lsernau/grh-lean/grh_show_term/ATTRIBUTION.md)。

These 17 community proofs use a separate Lake package. Their dependencies do not enter the [21 headline theorems](../README.md). 两套工程分别锁定依赖，请勿合并导入路径。

### 从干净检出复现 · Reproduce

安装 [elan](https://github.com/leanprover/elan) 和 Python 3.9+。以下命令从仓库外开始，已检出时可从对应目录的 `lean --version` 开始。

```sh
git clone https://github.com/OurGoldbachProofs/anon-manuscript.git
cd anon-manuscript/00-all-scales-eps-elliott/CommunityTasks
lean --version
lake exe cache get
lake build
python3 check.py
```

预期 Lean 4.36.0。沿用 [依赖锁](lake-manifest.json)，无需 `lake update`。缓存只用于 Mathlib 等依赖。Windows 可用 `python check.py`。内存紧张时先设置 `LEAN_NUM_THREADS=1`，失败后保留 `.lake` 重跑即可。

[check.py](check.py) 运行 `lake env lean Audit.lean`，逐一匹配 [Audit.lean](Audit.lean) 的 `#check` 与 `#print axioms`。成功时末行应为 `PASS: 17 declarations`。公理仅允许 `propext`、`Classical.choice`、`Quot.sound` 的子集。漏项、额外公理或 Lean 报错都会导致非零退出。请查看[本项目独立构建日志](https://github.com/OurGoldbachProofs/anon-manuscript/actions/workflows/eps-tasks.yml)，以相应提交的运行结果为准。上游验收不等同于本次重新构建通过。

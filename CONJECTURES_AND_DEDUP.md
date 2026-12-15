# 猜想查重与研究脉络总表 / Conjecture Deduplication and Research Lineage

本文件汇总 [`OurGoldbachProofs/anon-manuscript`](README.md) 全部主要工具（根目录 S 级旗舰 `00`, `12–19`、[`elliott-extensions/`](elliott-extensions/) `01–07` 与 [`conditional-reductions/`](conditional-reductions/) `11`）以及同期独立公开预印本仓库所对应的经典猜想与公开问题，逐项给出**文献查重范围（Beal / 算术几何线截至 `2026-12-15`，有限域多项式素数线截至 `2026-12-16`）**、**最邻近先驱与同期文献对比**、**研究脉络演进**与**诚实剩余开放边界**。

This document records the **literature deduplication audit (cutoff `2026-12-15` for Beal / arithmetic geometry and `2026-12-16` for function-field prime distribution)**, **closest prior and concurrent works**, **historical research lineage**, and **explicit open boundaries** for every conjecture and open problem addressed by the flagship tools (root S-tier flagships `00`, `12–19`, [`elliott-extensions/`](elliott-extensions/) `01–07`, and [`conditional-reductions/`](conditional-reductions/) `11`) and their standalone public preprint repositories.

> **检索与声明口径 / Scope & Disclaimer**
> - 定向查重覆盖 `arXiv`（`math.NT` / `math.AG` / `math.LO` / `cs.CC` / `cs.CR`）、主要数论与理论计算机期刊/会议、`IACR ePrint`、`ECCC`、`MathOverflow`、`Hexagon` 及公开开放问题目录，并逐行核对 `2026-12-12` 至 `2026-12-15` OpenAI `github.com/openai/math` 公开源码（Families `382`–`385`）及 MIT Andrew V. Sutherland 对 Alpöge 混淆 Lean 包的独立内核核验记录。
> - 检索阴性代表在截止日期前的定向核查中未发现同范围或更强可读证明，不构成绝对历史排他性声明；同期未审稿预印本与仅含声明档案（如 Alpöge 2026 年 12 月 7 日 `sorry` 档案、Eriksson、Jaswal、BDF `2510.12092`、Chocian `2609.26996`）均已透明标注并严格隔离，绝不作为黑箱前提。

---

## 一、总览速查表 / Master Deduplication & Lineage Summary

| 猜想 / 公开问题 / Conjecture or Problem | 工具 / Tool | 既有最高纪录与最邻近文献 / Prior Record & Closest Literature | 查重结论与精确增量 / Dedup Verdict & Exact Increment | 剩余开放边界 / Open Boundary |
| --- | --- | --- | --- | --- |
| **全维数 $`g \ge 1`$ 广义 Merel 一致扭点猜想**（含 $`g = 2, 3, 4`$）与 $`G_K`$-稳定循环子群精确当且仅当分类 | [15](15-full-g2-uniform-torsion-merel/) · [独立仓](https://github.com/OurGoldbachProofs/abelian-surface-uniform-torsion) | Merel (1996, $`g = 1`$)；Gaudron–Rémond (2018, CM)；Clark–Xarles (2008 Cor. 1.2(i), 各向异性约化)；Laga–Schembri–Shnidman–Voight ($`\mathbb{Q}`$ 极大阶 PQM)；Prasad (1989 体积/质量公式)；Looper–Yap (`2603.23396`) / Gao–Gu (`2608.22285`)；OpenAI Dec 12 (`383`+`384`, 源码未证)；Alpöge Dec 7 (`statements_only.tar.gz` #32 仅含 `sorry` 声明无证明) | **独立完整全维数可读证明 + Lean 4.36.0 核心链（不主张全球首公告优先权）**：由已证 `383 Theorem C(i)` + `384 Theorem r:main` + 普适阿代尔 Zarhin 属质量（M1–M3）与乘积簇 $`X = A \times (A/C)`$ 上 10 行公共 Morita 重数格杀招闭合**全部维数 $`g \ge 1`$ 与全部四类 Albert 型** $`\lvert A(K)_{\mathrm{tors}} \rvert \le B(g, d)`$，并证 $`G_K`$-稳定循环群精确当且仅当分类（Theorem D）、9 项 Type-A 反例与 40 条零公理 Lean 定理 + 6 项 480 分社区接口 | 界为存在性非有效界（不宣称多项式依赖于 $`d`$）；6 项深层算术几何接口暴露于 `community_tasks/Task01..06` 待社区端到端闭合 |
| **完整一维 Morton–Silverman 一致有界猜想（1994）**与变域一致动力学 Lang | [19](19-full-1d-morton-silverman-and-dynamical-lang/) | Morton–Silverman (1994)；Poonen (1998, $`z^2+c`$ 猜想 $`n\le 3`$)；Canci–Paladino (2016, 固定 $`\#S`$)；Looper (2021, 仅多项式且依赖 $`\operatorname{Disc}(K)`$)；OpenAI Dec 12 (`383 Theorem A`, 源码未证 Morton–Silverman) | **无先例重合 + Lean 4.36.0 核心链验证**：仅凭已证 `383 Theorem A` 一次性移除多项式假设与 $`\operatorname{Disc}(K)`$ 依赖，对全部有理映射 $`f:\mathbb{P}^1_K\to\mathbb{P}^1_K`$ 证得可计算 $`B(d,D)`$ 与 $`z^2+c`$（$`n\ge 2D+2`$）有效有限列举（61 条 Lean 4.36.0 定理 + 6 项社区接口） | 高维 $`\mathbb{P}^N`$（$`N \ge 2`$）一般端态射与 $`z^2+c`$ 在 $`\mathbb{Q}`$ 上的实际有限枚举执行 |
| **一般 Skolem 问题（1934）**、有效 SML 与正性问题 | [13](13-general-skolem-decidability-and-positivity/) · [独立仓](https://github.com/OurGoldbachProofs/general-skolem-decidability) | Lipton 等 (LICS 2022, 可逆 $`\le 7`$ 阶 / 局部整体 5 阶)；Bilu 等 (MFCS 2022, 弱 $`p`$-进 Schanuel 单根)；Bacik 等 (`2504.14413v4`, `2609.16392`)；Luca–Ouaknine–Worrell (`2607.15510`, 加强 Cramér)；OpenAI Dec 12 (`383 Theorem A`, 源码未证 Skolem) | **无先例重合**：仅凭已证 `383 Theorem A` 独立闭合任意有限阶（含重根与零根）代数 Skolem 判定与有效 SML，并证固定阶 $`\mathsf{P}`$ 算法与主单根正性判定 | 一般重根正性壁垒 $`n(1-\cos n\theta)+c\sin n\theta`$ 与可变阶复杂度 |
| **高维 Darmon 大像猜想（Darmon 4.1 / BCDF I 1.3）、无半单一致 Frey–Mazur、系数无关广义 Fermat 计数、Stoll 猜想 8.6 与模雅可比 $`J_{\mathrm{ns}}^+(p)`$ 秩** | [16](16-beal-darmon-big-image-witt2-and-concrete-closures/) · [独立仓](https://github.com/OurGoldbachProofs/beal-darmon-witt2-closures) | Darmon / BCDF I–II；Dahmen–Siksek (2014)；Stoll (*LNM* 2018 Thm. 8.8, $`p \le 53`$ 条件于猜想 8.6)；BPR (2013) + BDMTV (2023)；PVT (`2512.17845`)；**OpenAI Family `385`（`d8a83e95`, `PR #9`, `2026-12-15`：45 pp. *Beal's conjecture and primes of order three* + 655 模块 Lean `v4.34.1` 闭合完整 Beal，待同行评议与 `comparator` 终验）**；**Alpöge 15 混淆包（MIT Sutherland `2026-12-14–15` 完成 `41/41` 内核重放，`100,327` 模块 / `14,577,554` LOC，人类可读证明待公开）**；未审稿 Eriksson / Jaswal / BDF (`2510.12092`) / Chocian (`2609.26996`) | **独立于 $`(1,1,1)`$ Beal 闭合的五项不可替代原创资产（56 pp PDF + 18 Lean `v4.36.0` 模块 / 72 条零公理定理 + 12 社区接口）**：（1）**Theorem IV** $`(\mathbb{P}^1)^n`$ 上与任意系数 $`(a,b,c)`$ 无关的本原解一致上界 $`D_n`$ 及全部三族无界整体互素指数分类；（2）**Theorems I–II & Wave 14B Thm. C** 一般全实域高维 Darmon 大像、无半单限制一致 Frey–Mazur 与全 $`5 \le r < q`$ 三素数超几何负号族余有限模性；（3）**Theorem VII & Wave 14B Thm. 2** 原创证明 **Stoll 猜想 8.6** 二分公式、闭合 $`(5,5,7..59)`$ 及密度 $`\ge 1/12`$ Thue–Morse 族；（4）**Wave 14A** 全特征零基点进位插值、$`\operatorname{tow}_3(556)`$ 降层、零塔 Pasten $`8/3`$ 锁定与 4D CM Kummer 商 $`(\mathbb{Z}/N_*\mathbb{Z})^4`$；（5）**Wave 14B Prop. 4** 免 BSD 无条件证明 $`p \in \{19..43\}`$ 上 $`\operatorname{rank}_{\mathrm{MW}} J_{\mathrm{ns}}^+(p)(\mathbb{Q}) = g`$ | 完整 Beal 优先权归属同期已公开形式化工作（待学术评议与 `comparator` 核验）；本稿框架内有效小阈值、4D CM 同型类群上界、短核基构造（Escape E5）及三变动素数定维 Betti 增长仍为公开算术几何问题 |
| **Fouvry–Iwaniec 与对角二元二次型正幂 BV**、单底 Artin 原根与移位 $`P_6`$ | [12](12-fouvry-iwaniec-bombieri-vinogradov-and-artin/) · [独立仓](https://github.com/OurGoldbachProofs/fouvry-iwaniec-bv-and-artin) | Fouvry–Iwaniec (1997, $`q = 1`$)；Lam–Schindler–Xiao (2020, $`q = 1`$)；Grimmelt (2022, *ANT* 16, `1809.10008`, $`q \le (\log x)^A`$)；Merikoski (2025, `2302.11331`, $`q = 1`$) | **无先例重合**：首破 $`\theta > 0`$ 正幂 BV（全部正定对角型任意类数 $`< 1/8`$，可分解模 $`< 3/22`$），并首证 FI 单底 Artin 原根、移位与 Goldbach $`P_6`$、$`P^+(p+a) > p^{0.34367}`$、Titchmarsh 量级与移位 Erdős–Kac | 端点 $`1/8, 3/22`$、精确 Artin 密度常数、FI 有界间隔、$`a^2+b^4`$ 与 $`x^3+2y^3`$ 正幂 BV |
| **非 CM 椭圆曲线 Artin 原根猜想（Lang–Trotter 1977）** | [14](14-non-cm-elliptic-artin-and-sharp-points/) · [独立仓](https://github.com/OurGoldbachProofs/non-cm-elliptic-artin) | Gupta–Murty (1986 *Compositio*, GRH 下 $`r \ge 18`$ 满密度)；Gupta–Murty (1990 *Inventiones*, GRH+AHC 下 $`r \ge 11`$ 满密度，$`r \ge 7`$ 仅真子集密度)；Bhargava (`Hexagon 2610.00294v1`, CM 曲线) | **无先例重合**：纯 Dedekind ERH（免 AHC）下压至全部 $`r \ge 7`$ 满幂余项渐近（$`\kappa_r = (r-6)/(6r+4)`$），$`r = 6`$ Cohn–Elkies 收紧 $`11.82\%`$，双曲线 13 点与锐利 17 点单点生成（配 16 点壁垒） | 一般 $`r \le 6`$ 临界窗、单点正下密度与 $`r = 1`$ 原始猜想 |
| **全特征小有限域 $`\mathbb{F}_q[T]`$ 孪生素数与二元 Goldbach 猜想** 及固定 $`q = 3`$ 掩码 Hankel、指数 Chowla 与等次数 `1+1` | [17](17-small-q-fq-twin-primes-and-goldbach/) | Sawin–Shusterman (2022, *Annals*)；Conn (`q = 2^a >= 2^{19}`)；Lichtman (Dec 2026, `q >= (600ep)^2`)；Meng Tong (`2612.01293v1`, 奇 $`q \ge 50{,}000`$)；**Changlong Du (`2612.01386v1`/`2612.02006v1`, `2026-12-14`, 全体特征二 $`q = 2^a \ge 2`$ 孪生与相邻次 Goldbach)**；Sihan Chen (`2612.01695v1`, 奇素域相邻次 $`(n,n-1)`$)；Ruiyi Zhang (Dec 2026 $`q = 3`$ $`3^{n/2}`$) | **重大突破（`2026-12-16` 升级 + 11 道已上线 `www.goldbach.tech` 纯 Mathlib 社区题）**：奇特征压至 $`q \ge 1{,}511`$ 及 $`q^{23n/24}`$ 于 $`q \ge 249{,}811`$；特征二同次 `G2–G3` 压至 $`q \ge 2^{12}`$；固定 $`q = 3`$ 零 Betti 掩码 Hankel 突破半深度至 **$`K < \frac{3}{5}h + 1`$**（半程 $`Q^{-1/6}`$，分层峰值 $`Q^{-2/11}`$，对边酉保持 HS 迹刷新无条件峰值 **`Q^{-11/60}`** 于 $`\kappa = 11/20`$，配 `r = h+1` 精确 MUBs 与 Grassmann/Dirac 跨陪集相干锁）；指数两点 Chowla（$`18(d+e) \le (1-\eta)n`$）；固定 $`\mathbb{F}_3[t]`$ 等次数 `1+1` 与孪生素式无条件 **`[0.999049, 1.000951]`** + 双侧素因子与中间导体 $`d_0 \le (1-s-u)N`$ 全消 + 粗子单半群三片恒等式，**条件于纯无平方水平 `FF-AL-Kuznetsov(θ=0)` 压至 `< 74 ppm` 并闭合至精确 `1 + o(1)`** | 无条件证明非球面 `FF-AL-Kuznetsov(θ=0)` 以无条件闭合固定 $`\mathbb{F}_3[t]`$ 精确 `1 + o(1)`；$`5 \le q \le 729`$、特征二同次 `G2–G3`（$`q \le 2^{11}`$）与固定 $`q = 3`$ 跨陪集相位色散（$`K < \frac{3}{4}h`$ / 满深 $`K = h`$） |
| **薄素数、固定 $`q \in \{2,3\}`$ 与超稀疏二元 Goldbach 例外集** | [18](18-thin-prime-and-fixed-q-goldbach-exceptional-sets/) | Montgomery–Vaughan (1975)；Pintz (2024)；Droll (`2611.01394v1`, $`29/225`$ Lean 4)；Yafu Wang (`2612.00686v1`, $`0.12348`$)；Wren Aquila (`2611.01316v2`)；Brüdern–Perelli ($`S_\gamma`$)；Piatetski–Shapiro / ACPP 多项式目标 | **六项跨体系纪录**：任意类数混合薄素数达完整 GRH 地板 $`E_{F,1} \ll X^{1/2+\varepsilon}`$ + 首个幂省双薄 $`E_{F,2} \ll X^{1-1/1300+\varepsilon}`$；固定 $`q \in \{2,3\}`$ 击碎 $`q^{N/2}`$ 至 $`1/3 \to 29/225 \to 0.12347998`$（含 T12 502 万单纯形从零重建）；整数 GRH 次指数推进 + 匹配 Type-A 天花板；全面超越 ACPP / $`S_\gamma`$ / 全 $`c>1`$ PS / $`S_{2,r}`$ Ruelle $`1/\beta \approx 2.997643`$ | 逐点整数 `1+1`、小底双缺位、函数域 $`19/8`$ 接口与 $`S_\gamma`$ $`\gamma \ge 3/2`$ |
| **全尺度 Erdős–Pomerance–Sárközy（EPS）方程族与二元 Elliott** | [00](00-all-scales-eps-elliott/) · [03](elliott-extensions/03-polylog-short-interval-elliott/) · [04](elliott-extensions/04-numberfield-kubilius-and-2d-mrt/) · [05](elliott-extensions/05-gaussian-two-point-elliott/) | Tao (2016, 对数密度 1)；Tao–Teräväinen (`2512.01739v2`, 几乎所有尺度)；Andreevski (`2610.28328`, 对数密度 1 联合 LLT)；Lichtman (`2611.28392v1`)；Hughes (`2612.15815v1`, 固定移位)；Järviniemi–Teräväinen (`2303.05822`) | **无例外尺度突破 + 全量 Lean 验证**：`00` 消除例外尺度并完成纯 Mathlib 377 模块零公理验证；`03` 扩至任意 $`H \ge X/L^D`$ 与移动参数；`04`–`05` 闭合全数域 EPS 上界与高斯整数 $`\mathbb{Z}[i]`$ 圆盘双点 Elliott 及 $`\tau(z) = \tau(z+1)`$ | 幂次短区间、无界移动移位及一般数域完整双点 Elliott |
| **$`\mathrm{GL}(2)`$ 自守-乘性相关与 Walsh 非 CM 双平方移位渐近** | [01](elliott-extensions/01-gl2-automorphic-elliott/) · [06](elliott-extensions/06-rankin-selberg-square-elliott/) | Harcos (2001/2003 + 2023 勘误)；Kim (`2011.06142`, 同形式几乎所有移位)；Jiang–Lü (*IMRN* 2024, `2204.08215`, 满级无 AP 省 $`L^{-1}`$)；Walsh (`2610.40439v2` §1.2.4 提出双形式推广问题) | **覆盖 Walsh §1.2.4 非 CM 提问 + 最优指数**：`01` 任意级/AP 省 $`L^{a-2+\eta}`$ 匹配下界并给联合 Sato–Tate × Erdős–Kac LLT；`06` 重做短变量至 $`\frac{1}{2}\exp(L^{0.98})`$ 证固定移位双新形式平方渐近 | 固定移位完整 Sato–Tate × Erdős–Kac LLT、CM 形式与 Maass / 高秩情形 |
| **高阶乘性 $`U^s`$ 定量化与非线性多项式联合 LLT** | [02](elliott-extensions/02-quasipolynomial-us-multiplicative/) · [07](elliott-extensions/07-nonlinear-polynomial-multiplicative-llt/) | Frantzikinakis–Host (`1403.0945`, 定性)；MRTTZ (`2007.15644`, 定性)；MTW (`2405.12190`)；Teräväinen (`2401.03174`, `2610.03707v2`, 针对 $`\Lambda`$)；MRSTT II (`2411.05770`)；MPPTW (`2610.09567`) | **有效拟多项式定量化 + 非线性槽位二分**：`02` 给出任意 1-有界乘性函数有效拟多项式 $`U^s`$ 界与显式减模；`07` 刻画满尺度槽与短差槽相变（附精确反例）并证族 $`\mathcal{D} \cup \mathcal{F}`$ 的 $`(k+1)`$ 维联合 LLT | 混合同次多项式族（如 $`0, y^3, y^3+y^2, y^3+2y^2+y`$）与短窗 $`H \le C X^{1-2/s}`$ |
| **强哥德巴赫、孪生素数、Polignac 与完整 HL 的 `RCI` 复杂度-筛法归约** | [11](conditional-reductions/11-rci-hardness-implies-goldbach-and-hl/) | Pan (1982) / Murty–Vatwani (2017) / Huang–Li (`2005.03811v2`, 纯解析 $`\mathrm{EH}+\mathrm{EH}_\mu`$)；Tao (2007–2024 奇偶性-Natural Proofs 类比)；Kalai–Kumar–Volk (`2611.21201`, Nov 2026 全局 Möbius 伪随机，对哥德巴赫/孪生存在 $`1/\log H`$ 盲区) | **零先例跨界归约 + 零公理 Lean 验证**：首次以有限集命中守恒把 `RCI` 难解性归约至强哥德巴赫、孪生/Polignac/Sophie Germain 及完整 HL 极限 $`\rho \to 1`$，并证奇偶性对手下界 `NO-P-ADVERSARY`（56 条 Lean 4.36.0 定理） | `RCI` 难解性下界本身、具体筛界形式化及平均情况 RSA 黑盒分离 |

---

## 二、同期独立公开预印本索引 / Standalone Public Preprint Repositories

除主合集 `OurGoldbachProofs/anon-manuscript` 外，全部 5 项 S 级（`S` 与 `S-`）旗舰预印本与专门工具亦已按独立公开仓库正式上线：

| 公开仓库 / Public Repository | 对应工具与主题 / Scope | 状态 / Status |
| --- | --- | --- |
| [`OurGoldbachProofs/abelian-surface-uniform-torsion`](https://github.com/OurGoldbachProofs/abelian-surface-uniform-torsion) | Tool `15` (`P+L`, `9.8/10`) · **全维数 $`g \ge 1`$ 广义 Merel 定理**（Wave 13B $`g=3`$ + Wave 13D $`g=4`/全 $`g`$ 原地升级）与二维自包含证明（49 pp PDF + 8 Lean 模块 / 40 导出定理 + 6 项新增 480 分纯 Mathlib 社区接口，`\author{Anon.}`） | 已上线公开 / Live |
| [`OurGoldbachProofs/general-skolem-decidability`](https://github.com/OurGoldbachProofs/general-skolem-decidability) | Tool `13` · 一般 Skolem 问题（1934）全阶判定、固定阶 $`\mathsf{P}`$ 与主单根正性（13 pp PDF，`\author{Anon.}`） | 已上线公开 / Live |
| [`OurGoldbachProofs/beal-darmon-witt2-closures`](https://github.com/OurGoldbachProofs/beal-darmon-witt2-closures) | Tool `16` (`P+L`) · Beal 综合旗舰 v2：原 8 项定理 + 进位插值降塔至 $`\operatorname{tow}_3(556)`$ + 零塔 Pasten + 4 维 CM Kummer + 4 尖点 $`(2,5,p)`$ + 无穷三素数超几何 $`(r,q,p)`$ + Thue–Morse $`\ge 1/12`$ + 零 BSD 秩证书（56 pp PDF + 18 Lean 模块 / 72 导出定理 + 12 社区接口，`\author{Anon.}`） | 已上线公开 / Live |
| [`OurGoldbachProofs/fouvry-iwaniec-bv-and-artin`](https://github.com/OurGoldbachProofs/fouvry-iwaniec-bv-and-artin) | Tool `12` · Fouvry–Iwaniec 与对角二元二次型 BV（$`< 1/8, < 3/22`$）、单底 Artin 原根与 $`P_6`$（32 pp PDF，`\author{Anon.}`） | 已上线公开 / Live |
| [`OurGoldbachProofs/non-cm-elliptic-artin`](https://github.com/OurGoldbachProofs/non-cm-elliptic-artin) | Tool `14` · 非 CM 椭圆曲线 Artin 原根 $`r \ge 7, r = 6`$ 与显式 13 / 锐利 17 点定理（21 pp PDF，`\author{Anon.}`） | 已上线公开 / Live |
| [`OurGoldbachProofs/vilenkin-dirichlet-pairing`](https://github.com/OurGoldbachProofs/vilenkin-dirichlet-pairing) | 任意底 Vilenkin–Dirichlet 配对与块对角化算子理论 | 已上线公开 / Live |
| [`OurGoldbachProofs/erdos-p953`](https://github.com/OurGoldbachProofs/erdos-p953) | Erdős 问题 #953 平面避整数距离集合根号面积下界（Lean 4 形式化） | 已上线公开 / Live |

---

## 三、分猜想研究脉络与查重细目 / Per-Conjecture Research Lineage & Dedup Notes

### 1. 全维数 $`g \ge 1`$ 广义 Merel 一致扭点猜想与高维循环子群精确分类 — [Tool 15](15-full-g2-uniform-torsion-merel/)

| 阶段 / Stage | 文献 / Reference | 核心进展 / Milestone | 遗留瓶颈 / Remaining Bottleneck |
| --- | --- | --- | --- |
| 一维完全解决与 CM 情形 | [Merel (1996, *Invent. Math.*)](https://perso.imj-prg.fr/wp-content/uploads/merel-pub/torsion.pdf)；[Gaudron–Rémond (2018, *Proc. AMS*)](https://lmbp.uca.fr/~gaudron/art16.pdf) | Merel 彻底解决椭圆曲线（$`g = 1`$）一致扭点界；Gaudron–Rémond 解决全维数 CM 阿贝尔簇 | 非 CM 高维阿贝尔簇（哪怕 $`g = 2`$）近 30 年悬而未决 |
| 局部与受限族进展 | [Clark–Xarles (2008, *Canad. J. Math.*, Cor. 1.2(i))](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/FE99F6239E5F5B8995C4DEDB1B606EB9/S0008414X00019647a.pdf/local-bounds-for-torsion-points-on-abelian-varieties.pdf)；[Laga–Schembri–Shnidman–Voight](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/rational-torsion-points-on-abelian-surfaces-with-quaternionic-multiplication/1370790072197D04FAFF47FAB856E264)；Prasad (1989)；Bakker–Tsimerman (2015)；Abramovich–Várilly-Alvarado (2018)；Looper–Yap (`2603.23396`)；Gao–Gu (`2608.22285`) | 各向异性约化局部界（含 QM）；$`\mathbb{Q}`$ 上极大阶 PQM 界 18；固定数域满水平半稳定族或函数域情形 | 缺乏去掉主极化、极大自同态阶、半稳定假设以及统一处理全部四类 Albert 型与任意维数 $`g \ge 2`$ 的完整证明 |
| 底层几何输入与同期声明隔离 | Brunebarbe (2020, *Ann. Sci. ÉNS*, Cor. 1.6)；OpenAI Dec 12 (`383` Theorem C(i) + `384` Theorem `r:main`)；Alpöge Dec 7 (`statements_only.tar.gz` #32) | 射影 Baily–Borel 紧化 $`X_h(N)^*`$ 的一般型性 + 强 Bombieri–Lang 与 Dedekind ERH；OpenAI 源码未证二维或全维数 Merel；Alpöge 档案仅有无证明 `sorry` 占位符 | 需要独立构造任意极化 Zarhin 无损交格、普适非交换阶控制与跨越 $`n_D = 2`$ 五分支的全维数统一引擎 |
| **本文突破** | **[Tool 15](15-full-g2-uniform-torsion-merel/)（`P+L`，49 pp PDF + 8 Lean 模块 / 40 导出定理 + 6 社区接口）** | 完整闭合**全体维数 $`g \ge 1`$ 广义 Merel 定理** $`\lvert A(K)_{\mathrm{tors}} \rvert \le B(g, d)`$（Theorem A，含 Wave 13B $`g=3`$ 与 Wave 13D $`g=4`/全 $`g`$）：由普适阿代尔 Zarhin 属质量与 Prasad 精确因子（M1–M3）及单个乘积簇 $`X = A \times (A/C)`$ 上 10 行公共 Morita 重数格杀招导出 $`n_D d_0 \ge 2 \implies \lvert C \rvert \mid b(2g, d)^2`$，配极大 CM 域 $`v \mid 2, 3`$ Weil 界与全 $`d`$ 强归纳收官；同时证得无饱和 U3 切片（Theorem B）、$`G_K`$-稳定循环群精确当且仅当分类（Theorem D）、9 项 Type-A 反例与自包含 $`g = 2`$ 证明 | 存在性非有效界（不宣称多项式依赖于 $`d`$）；6 项算术几何接口待社区形式化接入闭环 |

---

### 2. 一般 Skolem 问题（1934）、有效 SML 与正性问题 — [Tool 13](13-general-skolem-decidability-and-positivity/)

| 阶段 / Stage | 文献 / Reference | 核心进展 / Milestone | 遗留瓶颈 / Remaining Bottleneck |
| --- | --- | --- | --- |
| 奠基 | Skolem (1934/1935) / Mahler (1935) / Lech (1953) | 证明任意特征零线性递推的零集为有限个孤立点并有限条算术级数（SML 定理） | 非构造性（使用 $`p`$-进 Strassmann 定理），无法判定孤立零是否存在 |
| 低阶与条件判定 | Ouaknine–Worrell (`1309.1914`, `1307.2779`)；[Lipton 等 (LICS 2022)](https://people.mpi-sws.org/~joel/publications/skolem_five22.pdf)；[Bilu 等 (MFCS 2022)](https://arxiv.org/pdf/2204.13417) | 解决可逆 $`\le 7`$ 阶、局部整体下 5 阶、弱 $`p`$-进 Schanuel 下单根 Skolem 与单根最终非负性 | 依赖未证数论猜想（指数局部整体 / $`p`$-进 Schanuel）或限于低阶与单根 |
| 近期障碍与进展 | [Bacik 等 (STACS 2026, `2504.14413v4`)](https://arxiv.org/abs/2504.14413v4)；[Bacik (`2609.16392`)](https://arxiv.org/pdf/2609.16392)；[Luca–Ouaknine–Worrell (`2607.15510`)](https://arxiv.org/abs/2607.15510) | 互素同时 Skolem；给出 $`(1+2^n)(1+(-4)^n)`$ 逐素幂局部整体反例；加强 Cramér–Granville 下的高度界 | 仍未在无局部整体 / 无 Cramér 假设下闭合任意阶一般 Skolem |
| 底层算术突破 | OpenAI (Dec 12, 2026, `383 Theorem A`, `Vojta/main.tex`) | 建立带有效常数的截断 Vojta 不等式 | 逐行查重源码确认其未陈述或证明 Skolem 判定，§15 下降尚缺内部例外因子大性、精确接触与无误差高度呈示 |
| **本文突破** | **[Tool 13](13-general-skolem-decidability-and-positivity/)（13 pp PDF）** | 仅从已证 `383 Theorem A` 独立证明全阶（含重根与零根）代数 Skolem 判定与有效 SML、固定阶确定性 $`\mathsf{P}`$ 算法与主单根正性判定 | 一般重根正性壁垒与可变阶复杂度明确列为开放边界 |

---

### 3. 高维 Darmon 大像、一致 Frey–Mazur、广义 Fermat 系数一致计数与 Stoll 猜想 8.6 — [Tool 16](16-beal-darmon-big-image-witt2-and-concrete-closures/)

| 阶段 / Stage | 文献 / Reference | 核心进展 / Milestone | 遗留瓶颈 / Remaining Bottleneck |
| --- | --- | --- | --- |
| 模方法与 Darmon 纲领 | Darmon；BCDF I–II；Khare–Thorne；FNS (*Compositio* 2020)；Bilu–Parent–Rebolledo (2013)；BDMTV (*Compositio* 2023 Thm. 1.2) | 提出高维 $`\mathrm{GL}_2(K)`$-型 Frey 簇大像猜想（Darmon Conj. 4.1 / BCDF I Conj. 1.3）并确定 $`X_{\mathrm{ns}}^+(17)(\mathbb{Q})`$ | 一般全实域高维大像与非半单一致 Frey–Mazur 悬而未决；$`J_{\mathrm{ns}}^+(p)`$ 在 $`p \ge 19`$ 缺乏免 BSD 的精确满秩证明 |
| 形式群下降与带系数 GFE 基准 | Dahmen–Siksek (*Acta Arith.* 2014)；Stoll (*LNM* 2018, Thm. 8.8 & Conj. 8.6)；Bombieri–Gubler / Abramovich–Voloch | Stoll 在假设猜想 8.6 与 Dedekind zeta 零点条件下处理 $`(5,5,p)`$ 至 $`p \le 53`$；经典高维 Bombieri–Lang 界依赖方程系数高度 | Stoll 猜想 8.6 二分公式未证；任意带系数广义 Fermat 方程缺乏系数无关一致解数上界与整体互素无界族精确分类 |
| `2026-12-14–15` 完整 Beal 同期公开进展 | OpenAI Family `385` (`github.com/openai/math`, commit `d8a83e95`, `PR #9`, `2026-12-15`, 45 pp. + 655 模块 Lean `v4.34.1`)；Alpöge 15 混淆包 + MIT Sutherland `41/41` 内核重放 (`100,327` 模块, `14,577,554` LOC) | OpenAI 以双 Frey 算术铅笔 + 三阶素数同时阿代尔张量比较给出完整三指数 Beal $`A^x + B^y = C^z`$ 证明与 Lean `v4.34.1` 源码（待同行评议与 `comparator` 核验）；Sutherland 独立重放验证 Alpöge 混淆包内核通过 | 同期 Beal 专攻 $`a = b = c = 1`$ 三指数方程闭合，并未包含 $`(\mathbb{P}^1)^n`$ 任意系数一致解数界、一般全实域 Darmon 大像、Stoll 猜想 8.6 原证、4D CM Kummer 商或 $`J_{\mathrm{ns}}^+(p)`$ 免 BSD 满秩证书 |
| **本稿独立原创定位** | **[Tool 16](16-beal-darmon-big-image-witt2-and-concrete-closures/)（`P+L`，56 pp PDF + 18 Lean `v4.36.0` 模块 / 72 条导出定理 + 12 社区接口）** | 交付五项独立于 Beal 闭合的永久性算术几何与丢番图工具：**Theorem IV** $`(\mathbb{P}^1)^n`$ 系数无关 GFE 一致计数与三族无界指数完整分类；**Theorems I–II & Wave 14B Thm. C** 高维 Darmon 大像、非半单一致 Frey–Mazur 与全 $`5 \le r < q`$ 负号超几何余有限模性；**Theorem VII & Wave 14B Thm. 2** Stoll 猜想 8.6 原证与 Thue–Morse $`\ge 1/12`$ 密度族；**Wave 14A** 全特征零基点进位插值、$`\operatorname{tow}_3(556)`$ 降层与 4D CM Kummer 商；**Wave 14B Prop. 4** $`p \in \{19..43\}`$ 上 $`J_{\mathrm{ns}}^+(p)`$ 免 BSD 精确满秩证书 | 4D CM 雅可比同型类群低指数上界、短核基显式构造与一般带系数 GFE 的可计算小常数化仍为开放研究方向 |

---

### 4. Fouvry–Iwaniec 与对角二元二次型正幂 BV、单底 Artin 原根与移位 $`P_6`$ — [Tool 12](12-fouvry-iwaniec-bombieri-vinogradov-and-artin/)

| 阶段 / Stage | 文献 / Reference | 核心进展 / Milestone | 遗留瓶颈 / Remaining Bottleneck |
| --- | --- | --- | --- |
| 奠基 | [Fouvry–Iwaniec (1997, *Acta Arith.* 79)](https://matwbn.icm.edu.pl/ksiazki/aa/aa79/aa7935.pdf) | 证明 $`p = \ell^2 + m^2`$（$`\ell`$ 素数）在 $`q = 1`$ 下的渐近公式 | 仅限 $`q = 1`$，无等差级数平均分布 |
| 二元型与稀疏坐标拓展 | [Lam (2018)](https://arxiv.org/abs/1812.08823)；[Lam–Schindler–Xiao (2020)](https://arxiv.org/abs/1809.10755)；[Merikoski (2025, *Compos. Math.*)](https://arxiv.org/abs/2302.11331) | 一般二元二次型 $`q = 1`$ 素坐标与稀疏坐标集渐近 | 仍停留在 $`q = 1`$（或无素数坐标限制） |
| 此前 BV 世界纪录 | [Grimmelt (2022, *ANT* 16, `1809.10008`)](https://arxiv.org/abs/1809.10008) | 将 FI 素数推广至对数幂模数 $`q \le (\log x)^A`$ 并证明 FI 三素数定理 | 分布幂指数仍为 $`\theta = 0`$（对数级），传统逐特征路线撞上无穷阶 Hecke Grössencharacter 零点壁垒 |
| **本文突破** | **[Tool 12](12-fouvry-iwaniec-bombieri-vinogradov-and-artin/)（32 pp PDF）** | 发明物理空间保同余直线平均 $`P_{qw}`$ + 引理 G + 有限域圆锥色散（免无穷阶 Hecke GRH），对全部正定对角型（任意类数）证一致 $`\theta < 1/8`$、可分解模推至 $`< 3/22`$，首证单底 Artin 原根、移位/Goldbach $`P_6`$、$`P^+ > p^{0.34367}`$、Titchmarsh 与 Erdős–Kac | 端点 $`1/8, 3/22`$、精确 Artin 密度常数、FI 有界间隔及 $`a^2+b^4, x^3+2y^3`$ 正幂 BV 仍开放 |

---

### 5. 非 CM 椭圆曲线 Artin 原根猜想 — [Tool 14](14-non-cm-elliptic-artin-and-sharp-points/)

| 阶段 / Stage | 文献 / Reference | 核心进展 / Milestone | 遗留瓶颈 / Remaining Bottleneck |
| --- | --- | --- | --- |
| 猜想提出 | Lang–Trotter (1977) | 提出椭圆曲线上点 $`P \in E(\mathbb{Q})`$ 生成 $`E(\mathbb{F}_p)`$ 的素数密度猜想 | 单点情形 $`r = 1`$ 在 GRH 下至今未解 |
| 高秩经典基准 | [Gupta–Murty (1986, *Compositio* 58)](https://www.numdam.org/item/CM_1986__58_1_13_0.pdf#page=4)；[Gupta–Murty (1990, *Inventiones* 101)](https://mrammurty-ai.github.io/gupta-murty3.pdf#page=2) | GRH 下 $`r \ge 18`$ 满密度；GRH+AHC 下 $`r \ge 11`$ 满密度，$`r \ge 7`$ 仅得真子集密度 | 分点子域引入 $`1/\ell`$ 级不可求和小素数主项，迫使依赖一般 Artin 全纯猜想（AHC）且丢失 $`r \ge 7`$ 满密度 |
| 相关进展与 CM 区分 | [David–Wu (`0812.2860`)](https://arxiv.org/abs/0812.2860)；[Jones–Pappalardi–Stevenhagen (`2304.03964`)](https://arxiv.org/abs/2304.03964)；[Bhargava (`Hexagon 2610.00294v1`)](https://hexagonmath.org/pdf/2610.00294v1#page=2) | 椭圆原根统计密度结构与 CM 曲线情形进展 | 非 CM 曲线免 AHC 的 $`r \ge 7`$ 满幂余项渐近、$`r = 6`$ 最优变分与小点集单点生成尚未突破 |
| **本文突破** | **[Tool 14](14-non-cm-elliptic-artin-and-sharp-points/)（21 pp PDF）** | 利用非正规 Borel 商直线子域与已证 Dedekind ERH（免 AHC）实现全部 $`r \ge 7`$ 满幂余项渐近，$`r = 6`$ 以 15 次 Laguerre Cohn–Elkies 证书收紧判据 $`11.82\%`$，证双曲线 13 点与锐利 17 点单点生成（压降 `169 -> 17`，配 16 点壁垒） | 一般 $`r \le 6`$ 临界窗与单点正下密度仍开放 |

---

### 6. 全尺度 EPS 方程族、多对数短窗与数域/高斯二元 Elliott — [Tools 00, 03, 04, 05](README.md)

| 阶段 / Stage | 文献 / Reference | 核心进展 / Milestone | 遗留瓶颈 / Remaining Bottleneck |
| --- | --- | --- | --- |
| 乘性均值与对数密度突破 | Matomäki–Radziwiłł (2016, *Annals*)；Tao (2016) | 乘性函数短区间均值定理与对数加权二元 Chowla / Elliott | 对普通无权二元相关仍留对数密度 0 例外尺度集 |
| 近期同步进展（2025–2026） | [Tao–Teräväinen (`2512.01739v2`)](https://arxiv.org/abs/2512.01739v2)；[Andreevski (`2610.28328`)](https://arxiv.org/abs/2610.28328)；[Lichtman (`2611.28392v1`)](https://arxiv.org/abs/2611.28392v1)；[Hughes (`2612.15815v1`)](https://arxiv.org/abs/2612.15815v1)；[Järviniemi–Teräväinen (`2303.05822`)](https://arxiv.org/abs/2303.05822)；[Kuś (`2605.19105v2`)](https://arxiv.org/pdf/2605.19105v2) | 几乎所有尺度 EPS 等值、对数密度 1 联合 LLT、固定非比例仿射式与相邻 Möbius 前缀界、窄扇区几乎素数 | 仍存在例外尺度、未覆盖移动移位或未闭合普通高斯圆盘二元 Elliott |
| **本文突破** | **[Tool 00](00-all-scales-eps-elliott/) (`P+L`)** · **[Tool 03](elliott-extensions/03-polylog-short-interval-elliott/)** · **[Tool 04](elliott-extensions/04-numberfield-kubilius-and-2d-mrt/)** · **[Tool 05](elliott-extensions/05-gaussian-two-point-elliott/)** | `00` 消除例外尺度完成全尺度 EPS / 2D 联合 LLT / 4 符号密度并经纯 Mathlib 377 模块 Lean 4.36.0 全量验证；`03` 扩至任意多对数短窗 $`H \ge X/L^D`$ 与移动参数；`04`–`05` 建立全数域 Kubilius/EPS 上界并闭合高斯整数 $`\mathbb{Z}[i]`$ 圆盘双点 Elliott 与 $`\tau(z) = \tau(z+1)`$ | 幂次短区间、无界移动移位与一般数域完整二元 Elliott 仍开放 |

---

### 7. $`\mathrm{GL}(2)`$ 自守-乘性相关与 Walsh 非 CM 双平方移位渐近 — [Tools 01, 06](README.md)

| 阶段 / Stage | 文献 / Reference | 核心进展 / Milestone | 遗留瓶颈 / Remaining Bottleneck |
| --- | --- | --- | --- |
| 移位卷积与此前基准 | [Harcos (2001/2003 + 2023 勘误)](https://arxiv.org/abs/math/0101096)；[Kim (`2011.06142`)](https://arxiv.org/abs/2011.06142)；[Jiang–Lü (*IMRN* 2024, `2204.08215`)](https://arxiv.org/abs/2204.08215) | Harcos 移位卷积；同满级形式几乎所有移位界；满级无 AP 的 $`L^{-1}`$ 界 | 未达最优对数幂、未保留任意级/AP 密度、未给逐个固定移位的双新形式平方渐近 |
| 明确提问与短变量框架 | [Walsh (`2610.40439v2` §1.2.4)](https://arxiv.org/abs/2610.40439v2)；[Hughes (`2612.15815v1`)](https://arxiv.org/abs/2612.15815v1) | Walsh 提出两全纯 Hecke 平方固定移位推广问题；Hughes 定理 28 需两长度 $`\ge x^{1/6}`$ | 短变量长度壁垒阻塞直接应用于 $`F_\phi(n) = \lvert\lambda_\phi(n)\rvert^2`$ |
| **本文突破** | **[Tool 01](elliott-extensions/01-gl2-automorphic-elliott/)** · **[Tool 06](elliott-extensions/06-rankin-selberg-square-elliott/)** | `01` 在任意级/AP 达到匹配下界的最优 $`L^{a-2+\eta}`$（非 CM 省 $`1.15117`$、CM 省 $`1.36338`$）与联合 Sato–Tate × Erdős–Kac LLT；`06` 重做短变量至 $`\frac{1}{2}\exp(L^{0.98})`$ 证出非 CM 固定移位双平方渐近 $`\sum F_\phi(n)F_\psi(n+h)`$（覆盖 Walsh §1.2.4 非 CM 情形）与 CM/Saito–Kurokawa 反例 | 固定移位完整联合 LLT 与 CM 情形双平方渐近仍开放 |

---

### 8. 高阶乘性 $`U^s`$ 一致性定量化与非线性多项式联合 LLT — [Tools 02, 07](README.md)

| 阶段 / Stage | 文献 / Reference | 核心进展 / Milestone | 遗留瓶颈 / Remaining Bottleneck |
| --- | --- | --- | --- |
| 定性结构与素数定量逆定理 | [Frantzikinakis–Host (`1403.0945`)](https://arxiv.org/abs/1403.0945)；[MRTTZ (`2007.15644`)](https://arxiv.org/abs/2007.15644)；[Leng–Sah–Sawhney (`2402.17994`)](https://arxiv.org/pdf/2402.17994)；[Teräväinen (`2610.03707v2`)](https://arxiv.org/pdf/2610.03707v2) | 一般乘性函数的定性高阶一致性；拟多项式 $`U^s`$ 逆定理与针对 $`\Lambda`$ 的四角 Type-II 逆定理 | 一般 1-有界随尺度变化乘性函数缺乏全区间有效拟多项式界与显式光滑×粗糙减模 |
| 非线性多项式位移相关 | [Teräväinen (`2401.03174`)](https://arxiv.org/pdf/2401.03174#page=9)；[MTW (`2405.12190`)](https://arxiv.org/pdf/2405.12190#page=3)；[Shao–Wang (`2505.16822`)](https://arxiv.org/pdf/2505.16822#page=3)；[MPPTW (`2610.09567`)](https://arxiv.org/abs/2610.09567) | 满尺度槽完整 Möbius/Liouville 乘积任意负对数幂节省与相位提取 | 缺乏满尺度槽 vs 短差槽的精确全局替换二分法及全格点高维联合 LLT |
| **本文突破** | **[Tool 02](elliott-extensions/02-quasipolynomial-us-multiplicative/)** · **[Tool 07](elliott-extensions/07-nonlinear-polynomial-multiplicative-llt/)** | `02` 给出有效拟多项式界 $`\exp(-c_s m_0^{1/E_s})`$、显式减模、$`k`$-AP 联合 LLT 及短窗反例 $`n^{2iX^2}`$；`07` 以 $`n^{\pm i(\log X)^2}`$ 精确刻画满尺度/短差槽相变，并在族 $`\mathcal{D} \cup \mathcal{F}`$ 上建立全格点 $`(k+1)`$ 维联合 LLT 与全部 $`2^{k+1}`$ 种 Liouville 符号模式 | 混合同次多项式族明确列为开放情形 |

---

### 9. 强哥德巴赫、孪生素数与完整 HL 的 `RCI` 复杂度-筛法归约 — [Tool 11](conditional-reductions/11-rci-hardness-implies-goldbach-and-hl/)

| 阶段 / Stage | 文献 / Reference | 核心进展 / Milestone | 遗留瓶颈 / Remaining Bottleneck |
| --- | --- | --- | --- |
| 经典筛界与采样/素性基础 | Bombieri–Vinogradov (1965)；Jurkat–Richert (1965)；BFI (1986)；Bach (1988)；Kalai (2003)；AKS (2004)；[Lichtman (2023)](https://arxiv.org/abs/2309.08522)；[Pascadi (2025)](https://arxiv.org/abs/2505.00653) | 线性筛上下界、非对称 Buchstab 改进与多项式时间预分解整数采样/素性判定 | 筛法受 Selberg 奇偶性障碍锁死，单独无法推出素数对 |
| 邻近解析等价与哲学类比 | Pan (1982)；Murty–Vatwani (2017)；[Huang–Li (`2005.03811v2`)](https://arxiv.org/abs/2005.03811)；Tao (2007–2024)；[Kalai–Kumar–Volk (`2611.21201`, Nov 2026)](https://arxiv.org/abs/2611.21201) | 纯解析 $`\mathrm{EH}+\mathrm{EH}_\mu`$ 等价；奇偶性-Natural Proofs 类比；全局 Möbius 伪随机猜想 | 全局 Möbius 在 $`[1, H]`$ 上对哥德巴赫/孪生天然差一个 $`1/\log H`$ 密度盲区，此前零严格 `RCI ⇒ Goldbach/Twins/HL` 复杂度归约 |
| **本文突破** | **[Tool 11](conditional-reductions/11-rci-hardness-implies-goldbach-and-hl/) (`L`, Lean 4.36.0)** | 以粗糙合数条件化把缺失素数放大为 $`\Omega(1/\log H)`$ 区分优势，在 Lean 4.36.0 零公理形式化有限集命中守恒（56 条定理）：由 `RCI` 与筛界假设推出强哥德巴赫、无穷多固定移位素数对（孪生/Polignac/Sophie Germain）、完整 Hardy–Littlewood 极限 $`\rho \to 1`$ 及奇偶性对手下界 `NO-P-ADVERSARY` | `RCI` 难解性假设本身与具体解析筛界作为显式类型假设输入 |

---

### 10. 全特征小有限域 $`\mathbb{F}_q[T]`$ 孪生素数与二元 Goldbach 及固定 $`q = 3`$ 掩码 Hankel — [Tool 17](17-small-q-fq-twin-primes-and-goldbach/)

| 阶段 / Stage | 文献 / Reference | 核心进展 / Milestone | 遗留瓶颈 / Remaining Bottleneck |
| --- | --- | --- | --- |
| 函数域奇偶突破与大 $`q`$ 阈值 | Sawin–Shusterman (2022, *Annals*)；Conn（特征二 $`q \ge 2^{19}`$）；Lichtman (`TwinGoldFqt`, Dec 2026, $`q \ge (600ep)^2`$)；Meng Tong (`2612.01293v1`, 奇 $`q \ge 50{,}000`$) | 借助 Möbius 超平面排列与 étale 上同调消除函数域奇偶性障碍，在充分大 $`q`$ 下证明孪生素数与 Goldbach | 奇特征阈值停在 $`50{,}000`$、素域与特征二阈值仍高（$`2^{19}`$），且未覆盖固定 $`q = 3`$ 的无 Betti 谱界 |
| 固定 $`q = 2, 3`$ 同期进展（截至 `2026-12-16`） | Changlong Du (`2612.01386v1`, $`q = 2`$ Chowla；**`2612.02006v1`, `2026-12-14`, 全体特征二 $`q = 2^a \ge 2`$ 孪生素数与相邻次 $`(n,n-1)`$ Goldbach**)；Sihan Chen (`2612.01695v1`, 奇素域相邻次 $`(n,n-1)`$)；Ruiyi Zhang (Dec 2026 $`q = 3`$ $`3^{n/2}`$) | Du 凭借特征 2 平方 Frobenius 线性化闭合全体偶素数幂孪生与相邻次 Goldbach；Chen 给出奇素域相邻次 $`(n, n-1)`$ 临界多项式框架 | 特征 3 仅保留 $`1/3`$ 密度三次偏移群（与特征 2 存在 $`1/6`$ 维数鸿沟）；未覆盖固定 $`\mathbb{F}_3[t]`$ 等次数 `1+1`、超越半程 $`T_4`$ 谱界与指数两点 Chowla |
| **本文突破** | **[Tool 17](17-small-q-fq-twin-primes-and-goldbach/)（39 pp PDF + `MANUSCRIPT.md` Thms IV–V §§10–16 + 11 道 `www.goldbach.tech` 社区题）** | 奇特征全素数幂与素域压至 $`q \ge 1{,}511`$ 及 $`O_q(q^{23n/24})`$ 于 $`q \ge 249{,}811`$；特征二同次 `G2–G3` 压至 $`q \ge 2^{12}`$；固定 $`q = 3`$ 零 Betti 掩码 Hankel 突破半深度至 **$`K < \frac{3}{5}h + 1`$**（半程 $`Q^{-1/6}`$，分层峰值 $`Q^{-2/11}`$，对边酉保持 HS 迹刷新无条件峰值 **`Q^{-11/60}`** 于 $`\kappa = 11/20`$，配 `r = h+1` 精确 MUBs 与两道跨陪集相干锁）；指数两点 Chowla（$`18(d+e) \le (1-\eta)n`$）；等次数 `1+1` / 孪生素式无条件 **`[0.999049, 1.000951]`** + 双侧素因子与中间导体 $`d_0 \le (1-s-u)N`$ 全消 + 粗子单半群三片恒等式，**条件于纯无平方水平 `FF-AL-Kuznetsov(θ=0)` 压至 `< 74 ppm` 并闭合至精确 `1 + o(1)`**（明确标定球面 Bruhat–Tits 树在 $`2d_z + d_r < k_m + k_n + 4`$ 的无穷远分歧谱阈值） | 无条件证明非球面 `FF-AL-Kuznetsov(θ=0)` 闭合固定 $`\mathbb{F}_3[t]`$ 精确 `1 + o(1)`；$`5 \le q \le 729`$、偶 $`q \le 2^{11}`$ 同次 `G2–G3` 与固定 $`q = 3`$ 跨陪集相位色散（$`K < \frac{3}{4}h`$ / 满深 $`K = h`$）仍开放 |

---

### 11. 薄素数、固定小域与超稀疏二元 Goldbach 例外集 — [Tool 18](18-thin-prime-and-fixed-q-goldbach-exceptional-sets/)

| 阶段 / Stage | 文献 / Reference | 核心进展 / Milestone | 遗留瓶颈 / Remaining Bottleneck |
| --- | --- | --- | --- |
| 经典与 2026 年底整数/函数域例外集 | Montgomery–Vaughan (1975)；Pintz (2024)；Droll (`2611.01394v1`, $`29/225`$ Lean 4)；Yafu Wang (`2612.00686v1`, $`3087/25000 = 0.12348`$)；Wren Aquila (`2611.01316v2`) | 整数 GRH 下 Goldbach 例外集推进至 $`0.12348`$（Lean 4 至 $`29/225`$） | 固定小域 $`q \in \{2, 3\}`$ 仍滞留 $`q^{N/2}`$、薄素数（FI 型）缺正幂例外集界、超稀疏目标序列上界粗糙 |
| **本文突破** | **[Tool 18](18-thin-prime-and-fixed-q-goldbach-exceptional-sets/)（42 pp PDF）** | 任意类数对角型混合薄素数达完整 GRH 地板 $`E_{F,1}(X) \ll X^{1/2+\varepsilon}`$ 与首个幂省双薄 $`E_{F,2}(X) \ll X^{1-1/1300+\varepsilon}`$；临界随机 Chen–Stein 全覆盖与显式缺位素数；固定 $`q \in \{2, 3\}`$ 击碎 $`q^{N/2}`$ 至 $`1/3 \to 29/225 \to 0.12347998`$（含 $`\mathrm{GL}_2`$ $`\vartheta = 0`$ 谱界与 502 万单纯形 T12 重建）；整数 GRH 次指数推进 + 匹配 Type-A 天花板；全面击败 ACPP / $`S_\gamma`$ / 全 $`c > 1`$ PS / Bose–Chowla / $`S_{2,r}`$ 精确 Ruelle 阈值 $`1/\beta \approx 2.997643`$ | 逐点整数 `1+1`、小底双缺位、函数域 $`19/8`$ 接口与 $`S_\gamma`$ $`\gamma \ge 3/2`$ 明确列为开放 Type-B |

---

### 12. 完整一维 Morton–Silverman 猜想（1994）与变域一致动力学 Lang — [Tool 19](19-full-1d-morton-silverman-and-dynamical-lang/)

| 阶段 / Stage | 文献 / Reference | 核心进展 / Milestone | 遗留瓶颈 / Remaining Bottleneck |
| --- | --- | --- | --- |
| 猜想提出与经典特例 | Morton–Silverman (1994)；Poonen (1998)；Canci–Paladino (2016)；Baker (2009) | 提出射影空间端态射预周期点一致有界猜想；建立固定坏约化素位个数 $`\#S`$ 或特定二次多项式小周期结果 | 坏素位个数无界与一般非多项式有理映射长达 32 年未解 |
| 条件多项式突破 | Looper (2021) | 在 $`abc`$ / Vojta 假设下证明多项式映射对固定数域 $`K`$ 的预周期点有界 | 依赖多项式完全分歧不动点 $`\infty`$，且常数依赖 $`\operatorname{Disc}(K)`$（无法在 $`[K:\mathbb{Q}]\le D`$ 上一致） |
| **本文突破** | **[Tool 19](19-full-1d-morton-silverman-and-dynamical-lang/) (`P+L`, 23 pp PDF + 8 Lean 模块 / 61 条定理)** | 仅从已证 `383 Theorem A` 通过 $`(\mathbb{P}^1)^m`$ 单次并集截断、Baker 迭代行列式、3 锚点插值与笛卡尔避障，同时消除多项式假设与 $`\operatorname{Disc}(K)`$ 依赖，闭合完整一维 Morton–Silverman、变域一致动力学 Lang、$`\overline{M}_{0,n}`$ 精确斜率 $`\tau_n \asymp 1/n`$ 与 $`z^2+c`$（$`n\ge 2D+2`$）有效有限列举 | 一般高维 $`\mathbb{P}^N`$（$`N\ge 2`$）端态射（已由 `A7` 精确隔离缺口）与 $`\mathbb{Q}`$ 上 Poonen 界 $`n\le 3`$ 的实际搜索计算 |

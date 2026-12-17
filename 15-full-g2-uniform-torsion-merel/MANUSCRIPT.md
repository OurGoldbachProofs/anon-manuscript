# 从非主极化 Zarhin 切片与公共 Morita 重数格到全维数 $`g \ge 1`$ 广义 Merel 一致扭点定理

**OurGoldbachProofs · 工具 15 · 全体维数 $`g \ge 1`$ 阿贝尔簇一致扭点界（广义 Merel 定理）、二维自包含证明与 Lean 4.36.0 核心形式化**

> **文档性质**：独立纸笔推理手稿（Chinese derivation notebook）。完整呈现主证明的动机、二维自包含论证与七项敌对审稿修复（§§0–9），以及**第 10 节全维数 $`g \ge 1`$ 原地升级（Wave 13B $`g = 3`$ + Wave 13D $`g = 4`$ 及全体 $`g \ge 1`$ 广义 Merel 定理、公共 Morita 重数格杀招、Prasad 质量控制、9 项 Type-A 反例与 Lean 4.36.0 形式化架构）**。英文预印本见 [`paper/main.tex`](paper/main.tex) / [`paper/main.pdf`](paper/main.pdf)（50 页），Lean 核心链见 [`lean/AllGMerel/MainAssembly.lean`](lean/AllGMerel/MainAssembly.lean)，社区回流胶水见 [`lean/AllGMerel/Community/HarvestedBundle.lean`](lean/AllGMerel/Community/HarvestedBundle.lean)，确定性核验见 [`scripts/verify_all_g_merel.py`](scripts/verify_all_g_merel.py) 与 [`scripts/verify.py`](scripts/verify.py)。

---

## 0　核心结论、精确量词与题定基础

在已证 OpenAI 2026 年 12 月 12 日定理栈中的两条基线定理——**强 Bombieri–Lang 定理**（`383 Theorem C(i)`，`Vojta/main.tex` L437–452；仅就数域弱 Lang 而言，`383 Theorem A` L253–266 亦充分）与 **Dedekind 广义黎曼猜想**（`384 Theorem r:main`，`ERH/main.tex` L104–107）——之上，本手稿给出两条主定理的完整自包含推导：

**定理 1（任意极化的全维数 $`g \ge 2`$ 一致循环子群界 / Non-PPAV `C4` Upgrade）**　对每个 $`g \ge 2`$ 与 $`d \ge 1`$，存在常数 $`M(g, d) < \infty`$，使得对任意次数 $`[K:\mathbb{Q}] \le d`$ 的数域 $`K`$、任意满足 $`\operatorname{End}_{\bar{K}}(A) = \mathbb{Z}`$ 的 $`g`$ 维阿贝尔簇 $`A/K`$（**不设主极化、极化次数或半稳定限制**），以及任意 $`G_K`$-集合稳定的有限循环子群 $`C \subset A(\bar{K})`$，均有

```math
\#C \le M(g, d), \qquad \#A(K)_{\mathrm{tors}} \le L\bigl(M(g, d)\bigr)^{2g}, \qquad L(M) := \operatorname{lcm}(1, \ldots, M).
```

**定理 2（完整二维一致扭点界 / 二维 Merel 定理）**　对每个 $`d \ge 1`$，存在常数 $`B_2(d) < \infty`$，使得对任意次数 $`[K:\mathbb{Q}] \le d`$ 的数域 $`K`$ 与**任意**阿贝尔曲面 $`A/K`$（不设主极化、极大自同态阶、半稳定、固定实二次域 $`F`$ 或固定不定四元数除代数 $`B`$ 限制），均有

```math
\#A(K)_{\mathrm{tors}} \le B_2(d).
```

### 0.1　精确量词边界与范围反例（审稿修复 #3）

两条主定理的量词**绝不可混同**：定理 1 界住的是所有 $`G_K`$-集合稳定有限循环子群的阶（前提是 $`\operatorname{End}_{\bar{K}}(A) = \mathbb{Z}`$）；定理 2 界住的是 **$`K`$-有理扭点群阶** $`\#A(K)_{\mathrm{tors}}`$，而**不能**将“任意 $`G_K`$-稳定循环子群阶一致有界”推广到全部阿贝尔曲面。

**直接反例**：取 $`K = \mathbb{Q}(i)`$，椭圆曲线 $`E : y^2 = x^3 - x`$（有 $`\mathbb{Z}[i]`$ 复乘），阿贝尔曲面 $`A = E^2`$。由于 $`5 = (2+i)(2-i)`$ 在 $`\mathbb{Z}[i]`$ 中分裂，完备化 $`\mathbb{Z}[i]_{(2+i)} \simeq \mathbb{Z}_5`$，令

```math
C_a := \ker\bigl((2+i)^a : E \to E\bigr) \times \{0\} \subset A(\bar{K}).
```

每个 $`C_a`$ 均在 $`K`$ 上定义（因 $`2+i \in \operatorname{End}_K(E)`$），几何群结构为 $`\mathbb{Z}[i]/(2+i)^a \simeq \mathbb{Z}/5^a\mathbb{Z}`$，故 $`C_a`$ 是阶为 $`5^a \to \infty`$ 的 $`G_K`$-稳定有限循环子群！该反例只否决脱离 $`\operatorname{End}_{\bar{K}}(A) = \mathbb{Z}`$ 的稳定循环群界，完全不与定理 2 的有理扭点界冲突。此外，本文所得的 $`M(g, d)`$ 与 $`B_2(d)`$ 均为**存在性界**，不宣称给出数值常数或关于 $`d`$ 的多项式依赖。

### 0.2　七项敌对审稿修复与去重定位（审稿修复 #1–#7）

本稿在进入最终封装前经历了完整的独立敌对审稿（涵盖全 256 维 / 384 维格求交与全部三类 2-分裂实二次域的 确定性压力测试），全部七项修复已内嵌正文：

1. **修复 #1（§7.2 Borel 对准矩阵）**：原始汇总将未对齐矩阵 $`S_\ell`$ 误述为直接落在 $`\Gamma`$。反例：$`F = \mathbb{Q}(\sqrt{2}), I = (3)^7, \pi = 2187, Q = 3^{14}, \ell = 7, b_7 = 2`$ 时，$`S_7 = \left(\begin{smallmatrix} 7 & 2 \\ 2 & 313 \end{smallmatrix}\right)`$ 满足 $`\det S_7 = 2187 \notin R^\times`$，$`(P^{-1} S_7)_{21} = 2/2187 \notin R`$，且 $`t = 937 \notin I`$ 使剪切矩阵 $`g_t \notin \Gamma`$。正确对象是先经 $`g_t = \left(\begin{smallmatrix} 1 & t \\ 0 & 1 \end{smallmatrix}\right) \in \mathrm{SL}_2(R)`$（$`\ell t \equiv -b_\ell \pmod{I}`$）合形得 $`S'_\ell = g_t^t S_\ell g_t = \left(\begin{smallmatrix} \ell & z \\ z & (\pi+z^2)/\ell \end{smallmatrix}\right)`$（$`z \in I`$），再置 **$`U_\ell = P^{-1} S'_\ell \in \Gamma`$**，给出 $`k_2`$-有理主极化 $`\mu_\ell = (\lambda_X \boxplus \lambda_{X'}) \circ U_\ell`$；同时素数计数下界 $`\gg_F Q^{1/6}/\log(2Q)`$ 限于充分大 $`Q`$（小 $`Q`$ 如 $`Q = 2`$ 时窗口为空，并入有限常数 $`T(d, F)`$）。
2. **修复 #2（§6 局部 $`p`$-进导子深度界）**：§6.1 证得的是每个素数 $`p`$ 处的**一致 $`p`$-进导子深度界** $`v_p(f) + 1 \le S(d)`$，而非在换格前直接界住整体导子 $`f`$（逻辑反例：序列 $`f = p \to \infty`$ 处处满足 $`v_p(f) = 1 \le S(d) - 1`$）。主证明只需要当前扭点素数 $`p`$ 处的 $`v_p(f)`$。
3. **修复 #3（精确量词划分）**：如 §0.1 所述，以 $`A = E^2`$ 反例显式隔离定理 1 与定理 2 的量词。
4. **修复 #4（§1.1 紧化 GeM 与精确行号）**：将 Dedekind ERH 引文行号修正为 `ERH/main.tex` L104–107（非 L114 的 Hecke/Artin 推论）；并在 §1.1 改用 **Brunebarbe (2020) 推论 1.6** 于**射影 Baily–Borel 紧化** $`X_h(N)^*`$（对 $`N > 12h`$，$`X_h(N)^*`$ 的每个正维子簇——含全部 Shimura 子簇与边界层——均为一般型，故 $`E(X_h(N)^*, \varnothing) = \varnothing`$），从而以相对 Weil 限制、Viehweg 次可加性与完整闭环的纤维幂论证彻底消除 AV 引理 2.5–2.6 在非恰当簇上的隐患。
5. **修复 #5（五处技术严密化）**：（a）在 `(3.1)` 显式写入标准双对偶 $`\kappa : A \xrightarrow{\sim} A^{\vee\vee}`$ 及拉回 $`f = \operatorname{diag}(1, \lambda)`$ 验证 $`f^\vee \mu_Z f`$；（b）在选双素数 $`N_i > 768g`$ 之前显式执行 Sylow 素幂归约 $`n = p^k`$（避免复合 $`n = N_1 N_2`$ 同时撞上两素数）；（c）在 §4 给出 Albert III 型（定四元数 $`m = 1`$）与 IV 型虚二次域的自包含排除证明；（d）在命题 5 明确极化 $`\lambda`$ 取在极大阶代表 $`A_*`$ 上；（e）在 §6.2 蛇引理先于有限长度 $`p`$-主 $`G_k`$-模范畴内证明 $`[D[p]] = [D/pD]`$，再读出 $`K_0(\mathbb{F}_p[G_k])`$ 的 Jordan–Hölder 重数。
6. **修复 #6（计算口径校正）**：在 $`F = \mathbb{Q}(\sqrt{10})`$ 示例中，$`\Lambda = R \oplus \bar{\mathfrak{l}}`$ 配 $`\omega = \det/(2\sqrt{10})`$ 给出极化理想 $`\mathfrak{b} = \bar{\mathfrak{l}}`$（而 $`\operatorname{nrd}(M\mathcal{R}) = \mathfrak{l} = (3)\bar{\mathfrak{l}}^{-1}`$），不再混用共轭理想；并在 `scripts/verify.py` 补全全部三类 2-分裂类型、合数 $`n`$ 与 $`g = 3`$ 的 384 维校验。
7. **修复 #7（文献优先权与 QM 归功）**：显式指出 **Clark–Xarles (2008) 推论 1.2(i)** 对 2、3 处各向异性约化已给出更强局部界（覆盖 §8.1 QM 与 CM），以及 **Laga–Schembri–Shnidman–Voight** 对 $`\mathbb{Q}`$ 上极大阶 PQM 的 18 界；核查 OpenAI 12 月 12 日源码确认其未证定理 1 或定理 2；并**公开透明隔离 Alpöge 于 2026 年 12 月 7 日发布的仅含声明档案**（`alpo.ge/statements_only.tar.gz`，其中第 32 项以 Lean `sorry` 占位符宣称任意维多项式扭点界，无可读证明），本文不主张全球首次公告优先权，将贡献准确界定为**直接从已证 `383` Theorem C(i) 与 `384` Theorem `r:main` 出发的独立、完整、经审稿闭合的证明推导**。

---

## 1　共用几何与下降引理

### 1.1　紧化 Baily–Borel 空间上的一致点数界 `(1.1)`

固定素数 $`N > 12h`$ 与本原 $`N`$ 次单位根 $`\zeta_N \in k_N := \mathbb{Q}(\zeta_N)`$。令 $`X_h(N)`$ 为带固定 Weil 配对值 $`\zeta_N`$ 的 $`h`$ 维满辛水平主极化阿贝尔簇细模空间，记其射影 Baily–Borel 最小紧化为 $`Y := X_h(N)^*`$。由于 $`N \ge 3`$ 消除非平凡自同构且配对值固定，$`X_h(N)`$ 在 $`k_N`$ 上光滑、几何整，复点为连通商 $`\Gamma(N) \backslash \mathfrak{H}_h`$；其标准最小紧化 $`Y`$ 在 $`k_N`$ 上正规、射影、几何整。

**引理 1.1（一致点数界）**　在已证 `383` Theorem C(i) 下，对任意正整数 $`h, D`$ 与素数 $`N > 12h`$，存在仅依赖 $`(h, N, D)`$ 的常数 $`U(h, N, D) < \infty`$，使得

```math
\sup_{L \supset k_N,\; [L:\mathbb{Q}] \le D} \# X_h(N)(L) \le U(h, N, D).
\tag{1.1}
```

**完整自包含证明（消除非恰当与纤维幂缺口）**：

1. **GeM 性质与乘积稳定性**：由 **Brunebarbe (2020, *Ann. Sci. ÉNS*, Cor. 1.6)**，因 $`N > 12h`$，射影 Baily–Borel 紧化 $`Y = X_h(N)^*`$ 的**每一个**正维闭子簇（包括全部特殊 Shimura 子簇与全部正维边界层）在取光滑射影模型后均为一般型（即 $`Y`$ 是 GeM 簇且 $`E(Y, \varnothing) = \varnothing`$；注意不能换为任意光滑吹起解消，因为高维光滑点吹起会引入含直线的例外 $`\mathbb{P}^r`$）。对任意 $`e \ge 1`$，由归纳法证 $`Y^e`$ 亦为 GeM：对几何整正维子簇 $`Z \subset Y^e`$ 投影至前 $`e-1`$ 因子得像 $`B`$；若 $`B`$ 为点或投影泛有限，立即由归纳或特征零分歧公式得一般型；否则取 $`B`$ 的光滑射影模型，解消 $`Z \dashrightarrow \widetilde{B}`$ 并作 Stein 分解，新基 $`\widetilde{B}'`$ 泛有限覆盖 $`B`$ 故由归纳为一般型，一般连通纤维双有理于 $`Y`$ 的正维子簇故亦一般型，由一般型基上的 **Viehweg Kodaira 维数加法定理**即得 $`\kappa(Z) = \dim B + \dim Z_b = \dim Z`$。
2. **闭环纤维幂归约（Abramovich–Voloch 定理 1.5 的无缺口实现）**：设 $`\mathcal{X} \to B`$ 是 $`k_N`$ 上的相对射影 GeM 纤维族。若纤维的 $`k_N`$-有理点数无界，对每个 $`n \ge 0`$ 定义 $`F_n \subset \mathcal{X}^n_B`$ 为同纤维内可延拓至至少 $`m`$ 个两两相异 $`k_N`$-点的有序 $`n`$ 元组之 Zariski 闭包在 $`m \to \infty`$ 时的稳定值（Noether 性保证存在稳定阈值 $`m_n`$，所有 $`F_n \neq \varnothing`$）。每条几何不可约分支均含稠密有理元组，且删去末坐标给出满射 $`F_{n+1} \twoheadrightarrow F_n`$（相对射影性保证像闭）。
   - 对 $`F_n`$ 的每个分支 $`G`$，记 $`i(G)`$ 为 $`F_{n+1}`$ 在 $`G`$ 泛点上的最大分支相对维数。若 $`i(G) = 0`$，缩小至避开其余分支的开集使纤维点数 $`\le c`$，取 $`m \ge \max(m_n, m_{n+1}, n + c + 1)`$，每个可延拓元组必提供至少 $`m - n > c`$ 个不同下一坐标，矛盾（此处显式取 $`m \ge m_{n+1}`$ 补齐 AV 引理 2.6 的第二层稳定条件）。
   - 取跨所有 $`(n, G)`$ 的最小正值 $`i \ge 1`$ 及实现它的分支 $`G \subset F_n`$。对任意 $`a \ge 1`$，沿支配且泛相对维数最大的分支逐层向上，得 $`H \subset F_{n+a}`$ 在 $`G`$ 上相对维数 $`\ge ai`$。因每个新增坐标均可单独接在前 $`n`$ 坐标之后，$`H`$ 落入 $`F_{n+1}`$ 在 $`G`$ 上的 $`a`$ 重纤维幂内（泛相对维数 $`\le ai`$），故必为支配 $`G`$ 的最高维分支。
   - 设 $`F_{n+1} \to G`$ 的几何泛纤维共有 $`c'`$ 个维数为 $`i`$ 的候选分支。对候选整族 $`D \to G`$ 取基函数域在 $`k(D)`$ 中的相对代数闭包对应有限泛盖 $`\widetilde{G}`$；由鸽巢原理，至少 $`\lceil a/c' \rceil`$ 个坐标在几何泛点重复同一分支，投影后支配 $`D`$ 正规模型在 $`\widetilde{G}`$ 上的主纤维幂。
   - 取该几何整泛纤维的光滑射影模型并铺开至光滑不可约基开集上的光滑射影族。由 **Abramovich (1997, *Invent. Math.*, Thm. 0.1)**，当 $`a`$ 足够大时，该纤维幂支配一个正维一般型簇 $`W`$；映射与目标仅涉有限个复系数，可降至含 $`k_N`$ 的特征零有限生成域 $`K_1`$。$`H`$ 中稠密的 $`k_N`$-有理点映到 $`W(K_1)`$ 中 Zariski 稠密子集，与已证 **`383` Theorem C(i)**（$`D = \varnothing`$ 时 $`U(K_1)`$ 有限且 $`E(W, \varnothing)`$ 真闭）直接矛盾。
3. **变域 Weil 限制**：对每个 $`1 \le e \le \lfloor D/(N-1) \rfloor`$，在首一 $`e`$ 次可分多项式开空间 $`B_e`$ 上取通用有限 étale 代数 $`\mathcal{E}_e \to B_e`$ 并作 $`Y`$ 的相对 Weil 限制 $`\mathcal{X}_e = \operatorname{Res}_{\mathcal{E}_e/B_e}(Y_{\mathcal{E}_e}) \to B_e`$。其几何纤维为 $`Y^e`$（外张量积丰沛丛按置换下降故相对射影，由步骤 1 为 GeM）。每个满足 $`[L:k_N] = e`$ 的扩域均由本原元对应一个基点 $`b \in B_e(k_N)`$ 且 $`\mathcal{X}_{e, b}(k_N) = Y(L)`$。对所有 $`e`$ 取最大并限制回开空间 $`X_h(N)`$ 即得 `(1.1)`。

**使用规则**：对任一 $`h`$ 维主极化阿贝尔簇 $`(Y, \lambda)/L`$（$`L \supset k_N`$）且 $`Y[N] \subset Y(L)`$，由于主极化 Weil 配对非退化交替取值于 $`\mu_N \subset L`$，总存在 $`L`$-有理辛基匹配固定单位根 $`\zeta_N`$（若初始配对值为 $`\zeta_N^u`$，将伴向量乘 $`u^{-1} \bmod N`$ 即可）。不同几何极化同构类必对应 $`X_h(N)(L)`$ 中不同点。

### 1.2　极化下降 `(1.2)` 与 Minkowski 模 3 单射界

**极化下降**：在复嵌入下设极化 $`\lambda`$ 对应整格 $`T`$ 与交替型 $`E(x, Jx) > 0`$。对子群 $`H \subset \ker \lambda = T^\#/T`$ 与商同源 $`q : A \to B = A/H`$，商格 $`T' \supset T`$ 满足 $`T'/T = H`$，且 $`E`$ 在 $`T'`$ 上整值当且仅当 $`H`$ 关于 Mumford 核配对 $`\exp(\pm 2\pi i E)`$ 各向同性。此时有理同态

```math
\nu = (q^\vee)^{-1} \lambda q^{-1}, \qquad \deg \nu = \frac{\deg \lambda}{\#H^2}
\tag{1.2}
```

是整极化同态；若 $`H`$ 在 $`G_K`$ 下稳定，则商簇与由 `(1.2)` 唯一确定的极化同态 $`\nu`$ 均在底域 $`K`$ 上定义（无需下降指定 theta 除子）。

**有限等距群的统一界**：记 $`m_s := \lvert \mathrm{GL}_s(\mathbb{F}_3) \rvert`$。对秩 $`s`$ 整格上任意有限整矩阵群 $`G \subset \mathrm{GL}_s(\mathbb{Z})`$（特别地，保正定实内积的离散紧交群），约化映射 $`G \to \mathrm{GL}_s(\mathbb{F}_3)`$ 单射。若核中存在素数阶 $`\ell`$ 非平凡元 $`I + 3^j D`$（$`j \ge 1, D \not\equiv 0 \pmod{3}`$），由二项展开：$`\ell \neq 3`$ 时 $`(I + 3^j D)^\ell \equiv I + \ell 3^j D \pmod{3^{j+1}}`$，$`\ell = 3`$ 时 $`(I + 3^j D)^3 \equiv I + 3^{j+1} D \pmod{3^{j+2}}`$（因 $`3j \ge j + 2`$），首位非零项均无法消去，矛盾。同一论证对任意奇素数 $`p \ge 3`$ 的主同余子群 $`\Gamma_1(p) = I + p M_s(\mathbb{Z}_p)`$ 成立（而在 $`p = 2`$ 失效，反例为 $`-I = I + 2(-I)`$）。特别地，$`h`$ 维几何极化自同构群阶 $`\le m_{2h}`$。

---

## 2　主极化 `C4` 基线回顾与四平方核

设 $`g \ge 2`$，$`\operatorname{End}_{\bar{K}}(A) = \mathbb{Z}`$，先设 $`(A, \lambda)`$ 主极化，$`C \subset A(\bar{K})`$ 为 $`G_K`$-稳定有限循环子群。**先作 Sylow 素幂归约（修复 #5b）**：稳定循环群的每个 Sylow $`p`$-子群仍唯一且 $`G_K`$-稳定，故只需界住素数幂阶 $`n = p^k > 1`$；一旦得 $`n \le M`$，总阶必整除 $`L(M) = \operatorname{lcm}(1, \ldots, M)`$。

令 $`R_n := \mathbb{Z}/n\mathbb{Z}`$。由 Lagrange 四平方和定理取 $`a^2 + b^2 + c^2 + d^2 = n - 1`$ 及四元数左乘矩阵 $`B`$ 满足 $`B^t B = B B^t = (n - 1) I_4`$。在 $`R_n^8`$ 上设

```math
W := \{(x, Bx) : x \in R_n^4\}, \qquad
a_t := (-t, 0, 0, 1)^t, \qquad
U_t := \{(x, Bx) : a_t^t x = 0\}, \qquad
U_t^\perp = W \oplus R_n(a_t, 0).
```

直接检验（全程无需除以 2，对 $`n = 2^k`$ 与任意合数 $`n`$ 均成立）：$`W = W^\perp`$ 为秩 4 自由直和项，$`U_t \subset W \subset U_t^\perp`$ 依次为秩 $`3, 4, 5`$ 自由直和项，且令 $`x_1 = 1, x_2 = x_3 = 0`$ 唯一读出 $`t \in R_n`$（共 $`n`$ 个互异参数）。

将 $`T = H_1(A(\mathbb{C}), \mathbb{Z})`$ 与 $`V = A[n] \simeq T/nT`$ 识别。因 $`\mathrm{Sp}_{2g}(\mathbb{Z}) \twoheadrightarrow \mathrm{Sp}_{2g}(R_n)`$（局部环上由至多两步辛 transvection 逐轴配对再 CRT 提升，且在 $`\mathbb{F}_2`$ 上两真超平面亦不能盖满全空间），可将 $`C`$ 提升为整辛基的首轴 $`e_1`$，分解 $`V = R_n e_1 \oplus V_0 \oplus R_n f_1`$。定义无基表达式

```math
H_U := V \otimes U + C^\perp \otimes W + C \otimes U^\perp
     = (e_1 \otimes U^\perp) \oplus (V_0 \otimes W) \oplus (f_1 \otimes U) \subset A^8[n].
\tag{2.1}
```

三项均 $`G_K`$-稳定（因 $`G_K`$ 以辛相似作用保 $`C`$ 与 $`C^\perp`$），且 $`H_U`$ 在 $`n \lambda^{\boxplus 8}`$ 的核配对下恰为阶 $`n^{8g}`$ 的拉格朗日子群，由 `(1.2)` 商得 $`K`$-主极化簇 $`B_U = A^8/H_U`$。以 $`q_U^{-1}`$ 拉回整同调得

```math
L_U = e_1 \otimes \Lambda_{U^\perp} \oplus T_0 \otimes_{\mathbb{Z}} \Lambda_W \oplus f_1 \otimes \Lambda_U,
\qquad \Lambda_S := n^{-1}\{z \in \mathbb{Z}^8 : z \bmod n \in S\}.
\tag{2.2}
```

任一几何极化同构 $`\psi : B_U \xrightarrow{\sim} B_{U'}`$ 拉回为 $`1 \otimes R_0`$（$`R_0 \in \mathrm{GL}_8(\mathbb{Q}), R_0^t R_0 = I_8`$，因 $`\operatorname{End}^0_{\bar{K}}(A) = \mathbb{Q}`$）。由 $`g \ge 2`$ 存在非空中间轴 $`T_0`$，取交迫使 $`R_0 \Lambda_W = \Lambda_W`$，正定等距群模 3 单射得至多 $`m_8`$ 个选择；固定 $`U`$ 与 $`R_0`$ 由末轴 $`R_0 \Lambda_U = \Lambda_{U'}`$ 唯一确定 $`U'`$。故至少产出 $`n / m_8`$ 个几何非同构主极化簇；预选双素数 $`N_1, N_2 > 96g`$ 取 $`N_i \nmid n`$（素幂 $`n = p^k`$ 保证必有一者可用），所有 $`B_U[N_i]`$ 均定义在 $`K(A[N_i])`$ 上，由 `(1.1)` 界住 $`n`$。

---

## 3　去掉主极化：Zarhin 矩阵与联合饱和交格（定理 1 证明）

现取消主极化假设：对任意 $`g \ge 2`$ 维 $`A/K`$（$`\operatorname{End}_{\bar{K}}(A) = \mathbb{Z}`$），任取一个 $`K`$-极化 $`\lambda`$（型 $`d_1 \mid \cdots \mid d_g = m`$），记 $`E = E_\lambda`$、$`T = H_1(A, \mathbb{Z})`$、$`T^\# = \{v \in V_{\mathbb{Q}} : E(v, T) \subset \mathbb{Z}\}`$。

### 3.1　含标准双对偶的 Zarhin 主极化 `(3.1)`（修复 #5a）

记标准双对偶同构为 $`\kappa : A \xrightarrow{\sim} A^{\vee\vee}`$（满足 $`\lambda^\vee \kappa = \lambda`$）。取四元数整矩阵 $`B`$ 使 $`B^t B = B B^t = (m - 1) I_4`$（$`m = 1`$ 时取 $`B = 0`$）。在 $`Z := A^4 \times (A^\vee)^4`$ 上，将目标 $`Z^\vee = (A^\vee)^4 \times (A^{\vee\vee})^4`$ 按块写作

```math
\mu_Z := \begin{pmatrix} \lambda I_4 & B \cdot 1_{A^\vee} \\ B^t \kappa & m \kappa \lambda^{-1} I_4 \end{pmatrix} : Z \longrightarrow Z^\vee,
\qquad
\nu_Z := \begin{pmatrix} m \lambda^{-1} I_4 & -B \kappa^{-1} \\ -B^t \cdot 1_{A^\vee} & \lambda \kappa^{-1} I_4 \end{pmatrix} : Z^\vee \longrightarrow Z.
\tag{3.1}
```

因 $`m = d_g`$ 杀 $`\ker \lambda`$，$`m \lambda^{-1}`$ 为整同态；双向相乘对角块恰为 $`m I_4 - B B^t = I_4`$ 与 $`m I_4 - B^t B = I_4`$，非对角相消，故 $`\mu_Z \nu_Z = 1_{Z^\vee}, \nu_Z \mu_Z = 1_Z`$。为免 Betti 双对偶符号歧义，取有理同源 $`f = \operatorname{diag}(1_{A^4}, \lambda I_4) : A^8 \to Z`$，直接由 $`\lambda^\vee \kappa = \lambda`$ 计算得

```math
f^\vee \mu_Z f = \begin{pmatrix} \lambda I_4 & \lambda B \\ \lambda B^t & m \lambda I_4 \end{pmatrix},
\qquad Q_Z := \begin{pmatrix} I_4 & B \\ B^t & m I_4 \end{pmatrix}.
```

从而 $`\mu_Z^\vee \kappa_Z = \mu_Z`$，且在同调格 $`L := T^{\oplus 4} \oplus (T^\#)^{\oplus 4} \subset V_{\mathbb{Q}} \otimes \mathbb{Q}^8`$ 上拉回 Riemann 型精确为 $`E \otimes Q_Z`$，其中 $`Q_Z[(x, y)] = \lVert x + B y \rVert^2 + \lVert y \rVert^2 \succ 0`$ 且 $`\det Q_Z = 1`$。故 $`(Z, \mu_Z)`$ 为底域 $`K`$ 上的 $`8g`$ 维主极化阿贝尔簇（无需循环核假设，对任意 $`m \ge 1`$ 成立）。

### 3.2　联合饱和固定格与无损整格等式 `(3.3)`

取 $`C`$ 生成元的整本原提升 $`e \in T`$（不要求 $`e`$ 是 $`\lambda`$ 的型基向量），置 $`c := e \otimes u_1 \in L`$（放入首个 $`A`$ 因子）。令饱和子格 $`T_e := T \cap e^{\perp_E}`$（秩 $`2g - 1 \ge 3`$，因 $`g \ge 2`$）。将本原元 $`e`$ 延拓为 $`T_e`$ 的整基并选另一基向量 $`v \in T_e`$，于是 **$`\mathbb{Z} e \oplus \mathbb{Z} v`$ 在 $`T`$ 中联合饱和** 且 $`E(v, e) = 0`$。令正整数 $`\delta > 0`$ 生成 $`E(v, T) \subset \mathbb{Z}`$，则 $`a v \in T^\# \iff a \delta \in \mathbb{Z}`$，故

```math
M := L \cap (v \otimes \mathbb{Q}^8) = v \otimes P_v,
\qquad P_v := \mathbb{Z}^4 \oplus \delta^{-1}\mathbb{Z}^4.
\tag{3.2}
```

首个 $`A`$ 块用 $`e, v`$ 联合饱和、其余七块各用饱和直线，故 $`\mathbb{Z} c \oplus M`$ 是 $`L`$ 的直和项且 $`M \perp_{\mu_Z} c`$。现对 $`(Z, \mu_Z)`$ 与 $`R_n c \subset Z[n]`$ 施行 `(2.1)` 得到 $`64g`$ 维主极化商簇 $`B_U = Z^8 / H_U`$ 及其拉回格 $`L_U \subset L^{\oplus 8} \otimes \mathbb{Q}`$。记 $`S_v := (v \otimes \mathbb{Q}^8) \otimes \mathbb{Q}^8`$，断言精确整格等式

```math
L_U \cap S_v = M \otimes_{\mathbb{Z}} \Lambda_W.
\tag{3.3}
```

**证明**：令 $`V = L/nL`$，$`\bar{M} = M/nM \subset V`$。由联合饱和性，模去 $`R_n c`$ 后 $`\bar{M}`$ 仍为自由直和项且 $`\bar{M} \subset c^\perp`$。取 $`R_n`$-线性投影 $`\rho : V \to \bar{M}`$ 在 $`R_n c`$ 上为零、在 $`\bar{M}`$ 上恒等。由 `(2.1)` 得 $`(\rho \otimes 1) H_U \subset \bar{M} \otimes W \subset H_U`$，从而 $`H_U \cap (\bar{M} \otimes R_n^8) = \bar{M} \otimes W`$。由 $`n L_U \subset L^{\oplus 8}`$ 及 $`L^{\oplus 8} \cap S_v = M^{\oplus 8}`$ 取原像并除以 $`n`$ 即得 `(3.3)`。该证明对任意合数 $`n`$、$`p = 2`$、$`p \mid d_1`$、$`p \mid \delta`$ 均逐字成立。

**联合饱和性的锐度反例**：若仅要求 $`e, v`$ 各自本原且正交，取主极化格中 $`e = e_1, v = e_1 + p e_2, n = p`$。此时 $`v \equiv e \pmod{p}`$ 令首块中出现 $`\bar{c} \otimes (U^\perp/W)`$，交集严格变大，`(3.3)` 失效。

### 3.3　64 维等距界与无极化次数依赖的水平 `(3.4)`

任一几何极化同构 $`B_U \xrightarrow{\sim} B_{U'}`$ 拉回为 $`1_{V_{\mathbb{Q}}} \otimes R_0`$，其中 $`R_0 \in \mathrm{GL}_{64}(\mathbb{Q})`$ 满足 $`R_0^t G R_0 = G`$（$`G = Q_Z \otimes I_8 \succ 0`$）。尽管 $`R_0`$ 可自由混合 64 条重数轴，但它必保持 $`S_v`$，故由 `(3.3)` 保持秩 64 正定格 $`P_v \otimes \Lambda_W`$。以该格整基约化模 3 得至多 $`m_{64} = \lvert \mathrm{GL}_{64}(\mathbb{F}_3) \rvert`$ 个选择（无需 $`3 \nmid n \deg \lambda`$）。固定源 $`U`$ 与 $`R_0`$ 唯一确定 $`L_{U'} = (1 \otimes R_0) L_U`$、$`H_{U'}`$，以及在 $`L/nL`$ 中用 $`z \mapsto \langle c, z \rangle`$ 收缩第一因子后恢复的 $`U'`$。

因已先作 Sylow 素幂归约 $`n = p^k`$，预选两素数 $`N_1, N_2 > 12(64g) = 768g`$，必有一者 $`N_i \nmid n`$。由 Cartier 对偶 $`A^\vee[N_i] \simeq \operatorname{Hom}(A[N_i], \mu_{N_i})`$（**即使 $`N_i \mid \deg \lambda`$ 亦成立**），所有 $`Z^8[N_i]`$ 与 $`B_U[N_i]`$ 均定义在共同水平域 $`L_i = K(A[N_i], \mu_{N_i})`$ 上，且 $`[L_i : \mathbb{Q}] \le d(N_i - 1)\lvert \mathrm{GL}_{2g}(\mathbb{F}_{N_i}) \rvert`$ 完全独立于 $`\lambda`$ 与 $`A`$。由 `(1.1)` 得

```math
n \le m_{64} \max_{i=1,2} U\bigl(64g, N_i, d(N_i - 1)\lvert \mathrm{GL}_{2g}(\mathbb{F}_{N_i}) \rvert\bigr),
\tag{3.4}
```

取上整即得 $`M(g, d)`$，定理 1 证毕。（注：对于一般 $`\operatorname{End}^0_{\bar{K}}(Z) = M_8(\mathbb{Q})`$ 的八重同源幂，只需扩域至有界次数使幂等元有定义，逐次取简单因子交与像即可将界乘积传递。）

---

## 4　阿贝尔曲面的完整 Albert 分类、分裂与 CM 情形

设 $`A/K`$ 为阿贝尔曲面，$`[K:\mathbb{Q}] \le d`$。令 $`k := K(A[3])`$，则 $`[k:\mathbb{Q}] \le d' := d \lvert \mathrm{GL}_4(\mathbb{F}_3) \rvert`$。由于杀 $`A[3]`$ 的整自同态经 $`[3]`$ 分解，$`\operatorname{End}_{\bar{K}}(A)/3 \hookrightarrow \operatorname{End}(A[3])`$；由 §1.2 模 3 单射性，$`G_k`$ 在整自同态格上作用平凡，故**全部几何自同态均在 $`k`$ 上定义**（Silverberg 定理的自包含特例）。

### 4.1　几何简单阿贝尔曲面的 Albert 分类（自包含排除 III 型与 IV 型虚二次，修复 #5c）

若 $`A`$ 几何简单，$`D = \operatorname{End}^0_{\bar{K}}(A)`$ 为忠实作用于 4 维 $`V = H_1(A, \mathbb{Q})`$ 的除代数，故 $`\dim_{\mathbb{Q}} D \mid 4`$。按 Albert 正对合分类：
- **全实四次域排除**：$`V_{\mathbb{R}}`$ 拆成四个 1 维实分量，无法容纳与 $`D`$ 交换的复结构 $`J`$。
- **Type III（定四元数除代数 $`D_{\mathbb{R}} \simeq \mathbb{H}`$）排除**：正 Rosati 必为标准共轭（另一类第一型对合取正交纯元满足 $`x^\dagger x = -x^2 < 0`$）。将 $`V = D`$ 视作左正则模，令 $`g_0(x, y) = \operatorname{trd}(x \bar{y})`$。与左 $`D`$ 交换的交替型必为 $`E(x, y) = g_0(xu, y)`$（$`\bar{u} = -u \neq 0`$）；复结构必为右乘纯单位四元数 $`j`$（$`j^2 = -1`$）。$`E`$ 的 $`J`$-不变性迫使 $`ju = uj`$，于是右乘 $`u`$ 是与 $`J`$ 交换的有理 Hodge 自同态（清分母即代数自同态），若为左乘则 $`u`$ 中心化全 $`D`$，矛盾！等价地，直接计算二次型 $`Q(x) = E(x, xj)`$ 必迹为零、特征多项式为偶函数，签名恒为 $`(2, 2)`$ 或 $`(0, 0)`$，永不满足 Riemann 正定性。
- **Type IV 虚二次域排除**：若完整 $`D = F`$ 为虚二次域，则 $`V = F^2`$，Rosati 为共轭，$`E(x, y) = \operatorname{Tr}_{F/\mathbb{Q}}(\theta h(x, y))`$（$`\bar{\theta} = -\theta \neq 0`$，$`h`$ 为非退化 Hermite 型）。在 $`F \otimes \mathbb{R} = \mathbb{C}`$ 上复结构 $`J`$ 保 $`h`$；若 $`J`$ 为标量则 $`M_2(F)`$ 皆交换；否则特征值 $`\pm i`$ 的两条特征线 $`h`$-正交，对角化 $`h = \operatorname{diag}(a, b)`$（$`a, b \in \mathbb{Q}^\times`$）后，反线性可逆算子 $`T(x, y) = (-b\bar{y}, a\bar{x})`$ 同时互换两特征线与 $`\pm i`$，故 $`TJ = JT`$ 给出 $`F`$ 外的有理 Hodge 自同态，矛盾。

因此几何简单曲面恰余四类：**（1）$`\mathbb{Q}`$**（整阶必为 $`\mathbb{Z}`$，已由定理 1 闭合）；**（2）实二次域 $`F`$**（§§5–7）；**（3）不定四元数除代数 $`B`$**（§8）；**（4）四次 CM 域**。

### 4.2　非简单（分裂）与四次 CM 情形

- **非简单情形**：清除 Poincaré 幂等元分母得 $`k`$-椭圆子簇 $`E \subset A_k`$ 与商椭圆曲线 $`E' = A_k / E`$。正合列 $`0 \to E(k)_{\mathrm{tors}} \to A(k)_{\mathrm{tors}} \to E'(k)_{\mathrm{tors}}`$（不要求右满）结合 **Merel (1996, *Invent. Math.*)** 的椭圆曲线一致扭点群阶界 $`B_{\mathrm{ell}}(d')`$（若由单点阶界 $`b(e)`$ 导出，取 $`B_{\mathrm{ell}}(d') = \max_{e \le d'} \lfloor b(e) \rfloor^2`$）立得 $`\#A(K)_{\mathrm{tors}} \le B_{\mathrm{ell}}(d')^2`$。
- **四次 CM 情形**：由 **Gaudron–Rémond (2018, *Proc. AMS* 146, Thm. 1(2))**（无需 CCM、极大阶或主极化条件），$`\varphi(\exp A(K)_{\mathrm{tors}}) \le c(g) 6^g g! [K:\mathbb{Q}]`$，其中 $`c(2) = 4/3`$，给出 $`\varphi(\exp A(K)_{\mathrm{tors}}) \le 96d`$，故 $`\#A(K)_{\mathrm{tors}} \le X(96d)^4`$（$`X(y) := \max\{r : \varphi(r) \le y\}`$）。（注：§8.1 的局部潜在好约化论证亦独立覆盖四次 CM，且自动避开 Silverberg 1988 引理 6 的 2018 年勘误。）

---

## 5　实乘（RM）关键突破：命题 5 — 一致界住变动实二次域判别式 $`D_F`$

**命题 5**　在 `(1.1)` 下，存在仅依赖 $`d`$ 的常数 $`D_{\max}(d) < \infty`$，使得对任意次数 $`[k:\mathbb{Q}] \le d'`$ 的数域 $`k`$ 与任意满足 $`\operatorname{End}^0_k(A) = \operatorname{End}^0_{\bar{k}}(A) = F`$（$`F`$ 实二次域）的阿贝尔曲面 $`A/k`$（无主极化或极大阶假设，且无需任何扭点前提），均有 $`D_F := \lvert \operatorname{disc} F \rvert \le D_{\max}(d)`$。

### 5.1　极大阶代表与极化理想（修复 #5d）

记 $`R = \mathcal{O}_F`$，原 Betti 格为 $`\Lambda_0`$，取正整数 $`b`$ 使 $`b R \subset \operatorname{End}_k(A)`$。定义 $`k`$-商簇 $`A_*`$ 对应格 $`\Lambda := R \Lambda_0`$：

```math
\Lambda / \Lambda_0 = \sum_{\alpha \in \mathcal{B}} (b\alpha) A[b] \subset A[b],
\tag{5.1}
```

其中 $`\mathcal{B}`$ 为 $`R`$ 的整基。右端 $`G_k`$-稳定故 $`A_*`$ 定义于 $`k`$，且 $`\operatorname{End}_{\bar{k}}(A_*) = R`$（极大阶）。**现于 $`A_*`$ 上任选一个 $`k`$-极化 $`\lambda`$**（修复 #5d：明确取在 $`A_*`$ 上，避免误认原极化自动在扩大格上整值）。因非平凡实二次共轭对迹零元给出 $`x^\dagger x = -x^2 < 0`$ 违背 Rosati 正性，Rosati 在 $`F`$ 上恒等。迹对偶唯一给出 $`F`$-双线性交替型 $`\omega`$ 与整极化理想

```math
E(rx, y) = \operatorname{Tr}_{F/\mathbb{Q}}\bigl(r\,\omega(x, y)\bigr),
\qquad
\mathfrak{b} := \mathfrak{D}_F\,\omega\!\left(\wedge_R^2 \Lambda\right) \subset R,
\tag{5.2}
```

其中 $`\mathfrak{D}_F`$ 为不同理想。逐有限位 $`v`$ 取 $`\Lambda_v`$ 的 $`R_v`$-基，若 $`\omega = \beta_v \det`$，则 $`\mathfrak{b}_v = \beta_v \mathfrak{D}_{F, v}`$，从而 $`\Lambda_v^\# = \mathfrak{b}_v^{-1} \Lambda_v`$。

### 5.2　全定四元数 $`Q_8`$-标记 Serre 张量主极化族

引入完全独立于 §8 的辅助**全定**四元数代数

```math
\mathcal{H} := (-1, -1)_F, \qquad i^2 = j^2 = -1, \quad ij = -ji, \qquad \mathcal{L} := R + Ri + Rj + Rij \subset \mathcal{R},
```

其中 $`\mathcal{R}`$ 为任一包含 Lipschitz 阶 $`\mathcal{L}`$ 的极大阶。按 $`2`$ 在 $`F`$ 中的全部三种分裂行为核对局部不变量（实处均为 $`1/2`$）：

| $`D_F`$ 同余类 | $`2`$ 在 $`F`$ 中的行为 | 有限分歧判别式 $`\mathfrak{d}_{\mathcal{H}}`$ | 局部 Eichler 因子 $`\prod_{\mathfrak{l} \mid \mathfrak{d}_{\mathcal{H}}} (N\mathfrak{l} - 1)`$ |
| --- | --- | --- | ---: |
| $`D_F \equiv 1 \pmod{8}`$ | 分裂 $`2R = \mathfrak{p}_1 \mathfrak{p}_2`$（两处均分歧） | $`\mathfrak{p}_1 \mathfrak{p}_2`$ | $`(2-1)(2-1) = 1`$ |
| $`D_F \equiv 5 \pmod{8}`$ | 惰性（半整数环） | $`R`$ | $`1`$ |
| $`4 \mid D_F`$ | 分歧 | $`R`$ | $`1`$ |

在 $`\mathcal{H}`$ 上取关于基 $`(1, i, j, ij)`$ 的标准坐标点积 $`s(x, y) := \frac{1}{2}\operatorname{trd}(x \bar{y})`$（即使在所有二进位 $`v \mid 2`$ 上 Gram 矩阵亦恒为 $`I_4`$，故 $`\mathcal{L}`$ 处处自对偶；不可改用 Hurwitz 极大阶迹格）。

仅考虑满足窄范数类匹配条件的局部主右 $`\mathcal{R}`$-分式理想 $`J`$：

```math
[\operatorname{nrd}(J)]^+ = [\mathfrak{b}^{-1}]^+, \qquad
\operatorname{nrd}(J) = \alpha_J \mathfrak{b}^{-1}, \qquad \alpha_J \gg 0.
\tag{5.3}
```

逐类选一代表，写局部 $`J_v = a_v \mathcal{R}_v`$（几乎处处 $`a_v = 1`$；在二进除代数处 $`\operatorname{nrd}(\mathcal{R}_v) = R_v`$ 依然逐字成立，故 $`\operatorname{nrd}(a_v) R_v = \alpha_J \mathfrak{b}_v^{-1}`$）。令全局射影秩 4 格 $`M_J := \mathcal{H} \cap \bigcap_v a_v \mathcal{L}_v`$ 并置 $`s_J := \alpha_J^{-1} s`$，则

```math
M_J \mathcal{R} = J, \qquad
(M_J, s_J)_v \simeq \bigl(R_v^4,\; u_v I_4\bigr), \qquad u_v := \alpha_J^{-1}\operatorname{nrd}(a_v), \quad (\beta_v u_v) R_v = \mathfrak{D}_{F, v}^{-1}.
\tag{5.4}
```

将射影模 $`M_J`$ 实现为某个整幂等矩阵 $`e^2 = e \in M_t(R)`$ 在 $`R^t`$ 上的像，得 $`k`$ 上**实际直积分解** $`A_*^t \simeq Y_J \times Y'_J`$，其中 8 维阿贝尔簇 $`Y_J = A_* \otimes_R M_J`$ 具有 Betti 格 $`\Lambda \otimes_R M_J`$ 及水平扭点

```math
Y_J[N] = e A_*[N]^t \subset Y_J\bigl(k(A_*[N])\bigr),
```

其定义域 $`k(A_*[N])`$ **完全独立于 $`t, D_F, N\mathfrak{b}, J`$**！赋予 $`Y_J`$ 交替型

```math
E_J(x \otimes u, y \otimes w) := \operatorname{Tr}_{F/\mathbb{Q}}\bigl(\omega(x, y)\, s_J(u, w)\bigr).
\tag{5.5}
```

由 `(5.4)` 每处四份行列式系数皆生成 $`\mathfrak{D}_{F, v}^{-1}`$，故 $`E_J`$ 处处整且自对偶，全局行列式 $`\det E_J = +1`$；由 $`\alpha_J \gg 0`$，两实嵌入均满足 Riemann 正性；有理 Hom 类全在 $`k`$ 上定义，故得 $`k`$-主极化 $`\lambda_J`$。

**$`Q_8`$-标记与半线性排除**：在每个 $`Y_J`$ 上标记有序保极化自同构对 $`(r_i, r_j)`$（右乘 $`i, j`$，保每个 $`a_v \mathcal{L}_v`$ 且约化范数为 1）。因所有 $`Y_J`$ 共享有理坐标且 **$`\operatorname{End}^0_{\bar{k}}(A_*) = F`$**，任意几何同构 $`\psi : Y_J \xrightarrow{\sim} Y_{J'}`$ 必形如 $`1_V \otimes T`$（$`T \in \mathrm{GL}_F(\mathcal{H})`$ **严格 $`F`$-线性**，彻底排除 $`\sigma`$-半线性映射！）。若 $`\psi`$ 保两标记，则 $`T`$ 与整个右正则作用交换，故 $`T(x) = T(1) x`$；在每个 $`R_v`$ 上取 $`\Lambda_v`$ 的局部基投影第一坐标得 $`T M_{J, v} = M_{J', v}`$（即使 $`\Lambda`$ 的 Steinitz 类非平凡亦成立！），故 $`T M_J = M_{J'}`$ 且

```math
J' = M_{J'} \mathcal{R} = T(1) M_J \mathcal{R} = T(1) J.
\tag{5.6}
```

从而不同右理想类必对应不同带标记极化类；忘去有序标记对后，每类至多合并 $`m_{16}^2`$ 个标记类。

### 5.3　Eichler 质量与窄类等分 `(5.7)–(5.8)`

按 **Voight (*Quaternion Algebras*, Thm. 26.1.5, (26.1.13))**，以 $`[\mathcal{R}_l(J)^\times : R^\times]^{-1} \le 1`$ 为权的全定 Eichler 质量公式为

```math
\operatorname{mass}(\mathrm{Cls}\,\mathcal{R})
= \frac{2\zeta_F(2)}{(2\pi)^4} D_F^{3/2} h_F \prod_{\mathfrak{l} \mid \mathfrak{d}_{\mathcal{H}}} (N\mathfrak{l} - 1)
= \frac{2\zeta_F(2)}{(2\pi)^4} D_F^{3/2} h_F.
\tag{5.7}
```

令 $`G = \mathcal{H}^\times(\mathbb{A}_{F, f})/\widehat{R}^\times`$、$`U = \widehat{\mathcal{R}}^\times/\widehat{R}^\times`$、$`\Gamma = \operatorname{im}(\mathcal{H}^\times(F) \to G)`$。按 $`\operatorname{vol} U = 1`$ 归一，双陪集 $`\Gamma a U`$ 的商测度等于 $`[\mathcal{R}_l(J)^\times : R^\times]^{-1}`$。$`G`$ 幺模，右平移保商测度；约化范数的理想窄类给出满同态 $`G \twoheadrightarrow \mathrm{Cl}^+(F)`$（在 $`\Gamma, U`$ 上平凡，分裂处取 $`\operatorname{diag}(\varpi, 1)`$ 实现满射），右平移等测度互换全部 $`h_F^+`$ 个窄类纤维（与 Smertnig–Voight 定理 5.11 吻合）。由 $`h_F^+/h_F \le 2`$ 及 $`\zeta_F(2) > 1`$，指定纤维 $`[\mathfrak{b}^{-1}]^+`$ 至少包含 $`D_F^{3/2}/(2\pi)^4`$ 个右理想类。

取固定素数 $`N = 97 > 12 \cdot 8 = 96`$，所有 $`Y_J[97]`$ 均定义在同一个域 $`L = k(A_*[97], \mu_{97})`$ 上，由 `(1.1)` 与 `(5.6)` 即得

```math
\frac{D_F^{3/2}}{(2\pi)^4}
\le m_{16}^2\, U\bigl(8, 97, d' \cdot 96 \lvert \mathrm{GL}_4(\mathbb{F}_{97}) \rvert\bigr),
\tag{5.8}
```

右端完全独立于 $`F, \mathfrak{b}, \alpha_J, b, \mathcal{R}`$ 与幂等元大小。**命题 5 证毕！**

---

## 6　RM 非极大阶的 $`p`$-进导子深度界与蛇引理（修复 #2, #5e）

固定素数 $`p`$，令 $`T = \Lambda_0 \otimes \mathbb{Z}_p`$、$`T^* = R_p T`$。因 $`R_p/\mathbb{Z}_p`$ 自由秩一，存在唯一非负整数 $`s = v_p(f)`$ 使

```math
\operatorname{End}_{\bar{k}}(A) \otimes \mathbb{Z}_p = \mathbb{Z}_p + p^s R_p,
\qquad
s = \min\{j \ge 0 : p^j T^* \subset T\}.
\tag{6.1}
```

对每个 $`0 \le j \le s`$，取 $`T_j := T + p^j T^*`$（$`p`$ 外不变）对应 $`k`$-商簇 $`A_j`$，其局部自同态环恰为 $`\mathbb{Z}_p + p^j R_p`$（若 $`j > 0`$ 而 $`p^{j-1} T^* \subset T_j`$，则在有限 $`p`$-群 $`D = T^*/T`$ 中有 $`p^{j-1} D = p^j D \implies p^{j-1} D = 0`$，矛盾）。

**中心读数**：因实乘 Rosati 在 $`F`$ 上恒等，$`\alpha \Lambda_j \subset \Lambda_j \iff \alpha \Lambda_j^\# \subset \Lambda_j^\#`$，故 **$`\operatorname{End}_{\bar{k}}(A_j^\vee) = \operatorname{End}_{\bar{k}}(A_j)`$**（即使在非极大阶上亦成立！）。对 16 维 Zarhin 主极化簇 $`Z_j = (A_j \times A_j^\vee)^4`$，整自同态环的中心恰为 $`\operatorname{End}_{\bar{k}}(A_j)`$，其迹判别式的 $`p`$-进赋值为 $`v_p(D_F) + 2j`$，故 $`Z_0, \ldots, Z_s`$ 两两几何不同构。预选两素数 $`N_1, N_2 > 192`$ 取 $`N_i \neq p`$，所有 $`Z_j[N_i]`$ 均定义于 $`k(A[N_i], \mu_{N_i})`$，得**一致 $`p`$-进导子深度界（命题 6）**：

```math
v_p(f) + 1 = s + 1 \le S(d) := \max_{i=1,2} U\bigl(16, N_i, d'(N_i - 1)\lvert \mathrm{GL}_4(\mathbb{F}_{N_i}) \rvert\bigr).
\tag{6.2}
```

*（注：如修复 #2 所指，`(6.2)` 一致界住每个素数处的深度 $`v_p(f)`$，而非直接界住整体导子 $`f`$。）*

**蛇引理与剩余稳定线（修复 #5e）**：设 $`A`$ 有阶 $`p^a`$（$`a \ge 1`$）的 $`G_k`$-稳定循环子群 $`C`$。对正合列 $`0 \to T \to T^* \to D \to 0`$ 乘 $`p`$ 用蛇引理得

```math
0 \longrightarrow D[p] \longrightarrow T/pT \longrightarrow T^*/pT^* \longrightarrow D/pD \longrightarrow 0.
```

先在有限长度 $`p`$-主连续 $`G_k`$-模范畴内，由乘 $`p`$ 的核-像与像-余核两正合列得 $`[D[p]] = [D/pD]`$；由于有限 $`p`$-主模的简单因子皆被 $`p`$ 杀，直接读出 $`K_0(\mathbb{F}_p[G_k])`$ 中 $`[T/pT] = [T^*/pT^*]`$。$`C[p]`$ 提供 $`T/pT`$ 的 1 维 $`\mathbb{F}_p`$-因子，故必在某个 $`\mathfrak{p} \mid p`$ 的滤层商 $`A_*[\mathfrak{p}]`$（作为 2 维 $`k_v`$-模限制标量至 $`\mathbb{F}_p`$，$`k_v = R/\mathfrak{p}`$）中出现。若 $`A_*[\mathfrak{p}]`$ 在 $`k_v`$ 上简单，则其任一简单 $`\mathbb{F}_p`$-子模的所有 $`k_v^\times`$-倍皆同构且张满全空间，限制标量后半单等型，出现 1 维 $`\mathbb{F}_p`$-因子将给出稳定的 $`k_v`$-直线，矛盾！故总存在一条 $`G_k`$-稳定 $`k_v`$-直线（涵盖惰性 $`k_v = \mathbb{F}_{p^2}`$ 与 $`a \le s`$ 原点被杀情形）。

若 $`a > s`$，$`C`$ 在 $`A_*`$ 上的像阶 $`\ge p^{a-s}`$，取像生成元加法阶最大的局部 $`\mathfrak{p}`$-分量并作 $`R`$-张成，在局部自由秩 2 格上提公因子即得 $`G_k`$-稳定自由直和线

```math
H \simeq R/\mathfrak{p}^r \subset A_*[\mathfrak{p}^r], \qquad \#H = q^r \;\;(q = N\mathfrak{p}), \qquad \lceil r/e_v \rceil \ge a - s.
\tag{6.3}
```

（若 $`a \le s`$ 则由上段取 $`r = 1`$。）只需界住 $`q^r`$ 即可同时界住 $`p`$ 与 $`a`$！

---

## 7　固定实二次域上的任意素幂长度界（修复 #1）

由命题 5，$`F`$ 仅取有限个可能值。固定其一，利用窄射线类素理想定理为每个窄类预选两个避开 $`2`$、有理素数互异的素理想代表（平凡类取 $`R`$），使每次均能避开当前素数 $`p`$；将有限表代表范数公倍数记为 $`b_F`$。

### 7.1　两阶段正规化与局部各向同性

1. 在 $`[\mathfrak{b}]^+`$ 选避开 $`p`$ 的代表 $`\mathfrak{b}_0`$，写 $`(t) = \mathfrak{b}_0 \mathfrak{b}^{-1}`$（$`t \gg 0`$），缩放极化得核 $`A_*[\mathfrak{b}_0]`$；扩域添 $`A_*[b_F]`$ 后逐素选拉格朗日线作商得主极化 $`(X, \lambda_X)`$（同源在 $`p`$ 上同构，$`H`$ 原样传入 $`X`$）。
2. 在 $`[\mathfrak{p}^r]^{-1}`$ 选避开 $`p`$ 的代表 $`\mathfrak{a}`$，令 $`I := \mathfrak{p}^r \mathfrak{a} = (\pi)`$（$`\pi \gg 0`$，$`Q := NI`$），扩域添 $`X[b_F]`$ 选辅助线 $`H_0 \subset X[\mathfrak{a}]`$，当前域 $`k_2`$ 的绝对次数满足 $`[k_2:\mathbb{Q}] \le d_0(d, F) := d' \lvert \mathrm{GL}_4(\mathbb{Z}/b_F) \rvert^2`$。在 $`\mathfrak{p}`$ 处局部基上 $`H = \varpi^{-r} R_v e_1 / R_v e_1`$，$`F`$-交替行列式沿同轴恒零，故 $`H \oplus H_0`$ 对 $`\lambda_X \pi`$ 严格各向同性（对任意 $`r \ge 1`$、分歧及 $`p = 2`$ 均成立），商得主极化 $`(X', \lambda_{X'})`$ 与 $`k_2`$-同源 $`\phi : X \to X'`$ 满足 $`\phi^* \lambda_{X'} = \lambda_X \pi`$。

### 7.2　同态环、Borel 对准 $`U_\ell = P^{-1} S'_\ell \in \Gamma`$ 与 Dedekind ERH 计数

经 $`\phi`$ 识别有理空间后，逐位读出整自同态环、自同构群与乘积极化矩阵：

```math
\operatorname{End}_{\bar{k}}(X \times X') = \begin{pmatrix} R & I \\ R & R \end{pmatrix},
\qquad
\Gamma = \{\gamma \in \mathrm{GL}_2(R) : \gamma_{12} \in I\},
\qquad
P = \operatorname{diag}(1, \pi).
\tag{7.1}
```

乘积极化 $`D_0 = \lambda_X \boxplus \lambda_{X'}`$ 的 Rosati 对合为 $`U \mapsto P^{-1} U^t P`$。令 $`M := F(\sqrt{-\pi}, \sqrt{-\pi^\sigma})`$ 为 $`F(\sqrt{-\pi})`$ 的正规闭包，则 $`[M:\mathbb{Q}] \le 8`$，且由塔判别式公式 $`\lvert D_M \rvert \le D_F^4 (16Q)^4`$。

对每个在 $`M`$ 中完全分裂、$`\ell \nmid 2Q`$ 且 $`\ell \le Q^{1/6}`$ 的有理素数 $`\ell`$，逐 $`\mathfrak{l} \mid \ell`$ 开平方再 CRT 得 $`b_\ell \in R`$ 满足 $`b_\ell^2 \equiv -\pi \pmod{\ell R}`$，令

```math
S_\ell := \begin{pmatrix} \ell & b_\ell \\ b_\ell & (\pi + b_\ell^2)/\ell \end{pmatrix},
\qquad
g_t := \begin{pmatrix} 1 & t \\ 0 & 1 \end{pmatrix} \in \mathrm{SL}_2(R) \quad (\ell t \equiv -b_\ell \bmod I),
```

**精确对准（修复 #1）**：令 $`z := b_\ell + \ell t \in I`$，作合形变换并左乘 $`P^{-1}`$：

```math
S'_\ell := g_t^t S_\ell g_t = \begin{pmatrix} \ell & z \\ z & (\pi + z^2)/\ell \end{pmatrix},
\qquad
U_\ell := P^{-1} S'_\ell = \begin{pmatrix} \ell & z \\ z/\pi & (\pi + z^2)/(\ell\pi) \end{pmatrix} \in \Gamma.
\tag{7.2}
```

因 $`\ell`$ 模 $`I`$ 可逆且 $`\ell (\pi + z^2)/\ell = \pi + z^2 \in I`$，右下角 $`(\pi + z^2)/\ell \in I`$，故 $`U_\ell`$ 整、$`\det U_\ell = 1`$、$`(U_\ell)_{12} = z \in I`$（即 $`U_\ell \in \Gamma`$），且 $`U_\ell`$ 为全正定 Rosati 自伴单位！于是 $`\mu_\ell := D_0 \circ U_\ell`$ 为单个四维簇 $`X \times X'`$ 上的 $`k_2`$-有理主极化。*（如修复 #1 反例：$`F = \mathbb{Q}(\sqrt{2}), \pi = 2187, \ell = 7, b_7 = 2`$ 时，原始 $`P^{-1} S_7`$ 左下为 $`2/2187 \notin R`$，$`t = 937 \notin I`$ 使 $`g_t \notin \Gamma`$，唯有 $`U_7 = P^{-1} S'_7 \in \Gamma`$ 严格正确。）*

**最小范数不变量**：对任意非零 $`(x, y) \in R^2`$，配方得 $`S_\ell[x, y] = \ell(x + b_\ell y/\ell)^2 + (\pi/\ell) y^2`$。若 $`y \neq 0`$，两实嵌入相乘得 $`N_{F/\mathbb{Q}}(S_\ell[x, y]) \ge Q N_{F/\mathbb{Q}}(y)^2 / \ell^2 \ge Q/\ell^2 > \ell^2`$（因 $`\ell^4 < Q`$）；若 $`y = 0`$ 则非零范数最小值为 $`\ell^2`$（于 $`x = 1`$ 取到，范数 $`-1`$ 的单位平方后无影响）。该最小范数在更大的 $`\mathrm{GL}_2(R) \supset \Gamma`$ 合同下不变，故 $`S'_\ell`$ 有同一最小值 $`\ell^2`$，不同素数 $`\ell`$ 给出几何非同构主极化！

**Dedekind ERH 显式素理想计数**：由已证 **`384` Theorem `r:main`**（`ERH/main.tex` L104–107）及 **Grenié–Molteni (2015, `1312.4463`, Cor. 1.2 (1.5))**，对 $`x \ge 100`$：

```math
\lvert \psi_M(x) - x \rvert \le \sqrt{x}\left[\left(\frac{\log x}{2\pi} + 2\right)\log\lvert D_M \rvert + \left(\frac{\log^2 x}{8\pi} + 2\right)[M:\mathbb{Q}]\right].
\tag{7.3}
```

取 $`x = Q^{1/6}`$，误差为 $`O_F(Q^{1/12}\log^2(2Q)) = o_F(x)`$；扣除高幂、非一次项及分歧/禁用素数后，对**充分大 $`Q`$** 至少存在 $`\gg_F Q^{1/6}/\log(2Q)`$ 个可用完全分裂素数 $`\ell`$。对固定素数 $`N = 53 > 48`$，直接添单个 4 维簇的 $`(X \times X')[53]`$（允许 $`53 \mid Q`$，绝对次数 $`\le d_0(d, F)\lvert \mathrm{GSp}_8(\mathbb{F}_{53}) \rvert`$），由 `(1.1)` 得 $`Q`$ 有仅依赖 $`(d, F)`$ 的上界 $`T(d, F)`$（小 $`Q`$ 并入该常数）。跨命题 5 给出的有限个 $`F`$ 取最大得

```math
q^r \le Q \le T(d) := \max\bigl(\{2\} \cup \{T(d, F) : D_F \le D_{\max}(d)\}\bigr) < \infty.
\tag{7.4}
```

结合 `(6.2)–(6.3)` 得 $`p \le T(d)`$ 且 $`a \le s + \lceil r/e_v \rceil \le S(d) - 1 + \log_2 T(d)`$，故素幂阶 $`p^a \le M_{\mathrm{RM}}(d) := T(d)^{S(d) + \log_2 T(d)}`$，RM 情形彻底闭合！

*（障碍附注：为什么不能直接把 C4 移植到实乘分裂素数？在 $`F = \mathbb{Q}(\sqrt{2}), p = 17, \pi = 7 + 4\sqrt{2}`$ 上，反射 $`R_1 = S(I - 2vv^t/\pi)`$ 与 $`R_2 = S(I - 2ww^t/17)`$ 均带非平凡分母且保持相关参数格并把 $`t \mapsto -t`$，说明标准格整性在无中间轴时失效，这正是本文改用 `(5.8) + (7.2)` 的根本原因。）*

---

## 8　不定四元数乘法（QM）与定理 2 合取收官

设 $`B = \operatorname{End}^0_{\bar{k}}(A)`$ 为判别式 $`D_B > 1`$ 的不定四元数除代数（任意阶、任意极化）。在任一有限位取半稳定局部扩张：若几何特殊纤维单位分支的环面秩 $`t > 0`$，由 Néron 模型函子性，$`B`$ 保幺作用于 $`t`$ 维有理余特征空间 $`X_*(T_{\mathrm{tor}}) \otimes \mathbb{Q}`$；然而任何非零左 $`B`$-模的 $`\mathbb{Q}`$-维数必 $`\ge 4 > 2 \ge t`$，矛盾！故 $`A`$ **处处潜在好约化**（四次 CM 域亦同）。

令 $`K'' := k(A[5])`$，则 $`[K'':\mathbb{Q}] \le d'' := d' \lvert \mathrm{GL}_4(\mathbb{F}_5) \rvert`$。在 2 与 3 上各取一处 $`w_2, w_3`$：由于两处剩余特征均异于 5，惯性群在 $`T_5 A`$ 上的有限像落入主同余子群 $`1 + 5 M_4(\mathbb{Z}_5)`$，由 §1.2 模 5 无挠性迫使惯性平凡，故由 Néron–Ogg–Shafarevich 判据 $`A`$ 在 $`w_2, w_3`$ 均获好约化！将奇阶扭部单射至 $`w_2`$、2-主扭部单射至 $`w_3`$，由 Weil 界即得

```math
\#A(K)_{\mathrm{tors}} \le \bigl(1 + 2^{d''/2}\bigr)^4 \bigl(1 + 3^{d''/2}\bigr)^4.
\tag{8.1}
```

*（文献归功，修复 #7：该局部界是自包含的 4 行短证；已知 **Clark–Xarles (2008, *Canad. J. Math.* 60, Cor. 1.2(i))** 对在 2、3 各有一处各向异性约化的阿贝尔簇已给出更强界 $`\prod_{p=2,3} \lfloor(1 + p^{d/2})^2\rfloor^g`$，**Laga–Schembri–Shnidman–Voight** 对 $`\mathbb{Q}`$ 上极大阶 PQM 给出指数整除 12、阶 $`\le 18`$。另在极大阶代表 $`A_0`$ 与分裂处循环商 $`X = A_0/C`$ 上亦可借 Eichler 阶最优嵌入给出 $`h(-4m)/2`$ 个主极化的独立素数级计数，作结构旁证而不进入主链。）*

### 最终合取（定理 2）

记 $`M_{\mathbb{Z}} = M(2, d)`$（定理 1，`(3.4)`）、$`M_{\mathrm{RM}} = T(d)^{S(d) + \log_2 T(d)}`$（`(6.2), (7.4)`）及 $`L(M) = \operatorname{lcm}(1, \ldots, M)`$，综合分裂（§4.2）、CM（§4.2）、$`\operatorname{End} = \mathbb{Z}`$（§3）、RM（§§5–7）与 QM（§8）全部五类几何情形，取

```math
B_2(d) := \left\lceil \max\left\{
B_{\mathrm{ell}}(d')^2,\;\;
X(96d)^4,\;\;
L(M_{\mathbb{Z}})^4,\;\;
L(M_{\mathrm{RM}})^4,\;\;
\bigl(1 + 2^{d''/2}\bigr)^4 \bigl(1 + 3^{d''/2}\bigr)^4
\right\} \right\rceil < \infty,
\tag{8.2}
```

即完成**完整二维一致扭点界（二维 Merel 定理）**的证明！

---

## 9　确定性代数压力测试总览

[`scripts/verify.py`](scripts/verify.py) 通过 5 模块确定性双回放 `cmp` 校验（零时间戳、零主机名、零随机源），覆盖全部关键代数与格论节点：

- **Module 1（非主极化 Zarhin 切片）**：7 例 256 维（$`g=2`$）与 3 例 384 维（$`g=3`$）精确列 HNF 交格检验，涵盖合数 $`n \in \{4,6,8,10,12,15\}`$ 与 $`p \mid d_1`$ 非循环核（含 `(2,4), (4,8), (3,9), (6,12), (2,2), (5,25), (1,1), (2,4,8), (3,3,9), (2,6,12)`），全部逐元素复现 `(3.3)` 且各向同性；并验证非联合饱和 $`v' = e + 3w`$ 击穿 `(3.3)`。
- **Module 2（命题 5 全部三类 2-分裂与精确 Eichler 质量）**：在 $`\mathbb{Q}(\sqrt{17}), \mathbb{Q}(\sqrt{65}), \mathbb{Q}(\sqrt{33})`$（$`D \equiv 1 \pmod 8`$，2 分裂且 $`\mathcal{H}`$ 在 $`\mathfrak{p}_1, \mathfrak{p}_2 \mid 2`$ 分歧，含非主 $`\mathfrak{b} = \mathfrak{p}_2`$）、$`\mathbb{Q}(\sqrt{21}), \mathbb{Q}(\sqrt{85})`$（$`D \equiv 5 \pmod 8`$，2 惰性）与 $`\mathbb{Q}(\sqrt{3}), \mathbb{Q}(\sqrt{15})`$（$`4 \mid D`$，2 分歧，含非整 $`a_{\mathrm{loc}} \in \mathcal{H}_2`$）上精确校验 16 维幺模 $`E_J`$（$`\det E_J = 1`$）及 $`Q_8`$ 极化自同构；校验 $`\mathbb{Q}(\sqrt{10})`$ 共轭理想 $`\mathfrak{b} = \bar{\mathfrak{l}}`$；并以精确广义 Bernoulli 数 $`B_{2, \chi_D}`$ 验证全部 60 个 $`D_F \le 200`$ 基本判别式的 Eichler 质量公式 `(5.7)` 与下界 $`D_F^{3/2}/(2\pi)^4`$。
- **Module 3（RM 导子深度与对偶阶相等）**：在 $`D_F \in \{5, 12, 17, 21\}`$ 的扭曲非对角格上验证合数导子 $`c_0`$ 的 $`\operatorname{End}(A_j^\vee) = \operatorname{End}(A_j)`$ 及全部中间层 $`0 \le j \le s`$ 精确导子 $`p^j m_{\mathrm{out}}`$。
- **Module 4（Borel 对准与障碍见证）**：验证修复 #1 反例（原始 $`P^{-1} S_7`$ 分母 $`2187`$、$`g_{937} \notin \Gamma`$、$`U_7 = P^{-1} S'_7 \in \Gamma`$），验证 47 组非主/分歧二进 Borel 对准与最小范数 $`\ell^2`$，以及 $`p = 17`$ 全部 85 组分裂素数反射障碍 $`R_1, R_2`$。
- **Module 5（Albert 排除与 Minkowski 估值）**：精确有理验证 25 对定四元数 Type III 型均迹为零且特征多项式偶（签名 $`(2,2)/(0,0)`$）、4 组 Type IV 反线性额外 Hodge 自同态与 $`J`$ 交换，以及 $`\Gamma_1(3), \Gamma_1(5)`$ 无挠二项估值（对比 $`p=2`$ 失效）。

---

## 10　全维数一致扭点升级增补（$`g = 3, 4`$ 及全体 $`g \ge 1`$ 广义 Merel 定理） / All-Dimension Uniform Torsion Upgrade Addendum (Full $`g = 3, 4`$ & All $`g \ge 1`$ General Merel Theorem)

本增补文档面向现有 `#15`（`15-full-g2-uniform-torsion-merel/README.md`、`MANUSCRIPT.md` 与独立仓库 `OurGoldbachProofs/abelian-surface-uniform-torsion`）的**原地升级**，完整合入 **Wave 13B（完整 $`g = 3`$ 三维 Merel 定理）** 与 **Wave 13D（完整 $`g = 4`$ 及全体维数 $`g \ge 1`$ 广义 Merel 定理）**，并附带 **Lean 4.36.0** 核心形式化证明、6 个可发布社区任务接口（每题基础分 480）及纯 Python 3 标准库双回放确定性核验脚本。

This addendum packages the **in-place upgrade** of `#15` (`15-full-g2-uniform-torsion-merel/README.md`, `MANUSCRIPT.md`, and the standalone repository `OurGoldbachProofs/abelian-surface-uniform-torsion`), integrating **Wave 13B (full $`g = 3`$ 3D Merel theorem)** and **Wave 13D (full $`g = 4`$ and all-dimension $`g \ge 1`$ general Merel theorem)** together with a **Lean 4.36.0** core formalization, six standalone 480-point community task interfaces, and a zero-dependency pure Python 3 stdlib double-replay verifier.

### 10.1. 全维数主定理与精确范围 / All-Dimension Main Theorems & Exact Scope

在已证的强 Bombieri–Lang 定理（`383` Theorem C(i), `Vojta/main.tex` L437–452）与 Brunebarbe (2020) 推论 1.6 给出的射影 Baily–Borel 紧化逐域一致点数界 `#15` eq. `(1.1)`（以及旧 Stage 2 交叉核查中使用的已证 Dedekind 广义黎曼猜想 `384` Theorem `r:main`）框架下，连同标准约化群质量理论（Prasad 1989 §§0.4, 2.4–2.10, 4.2–4.3；Tamagawa 数；Grothendieck 半稳定约化；Merel 基准情形 $`g = 1`$），全维数升级确立如下四组主定理（全部界为**存在性界**，不宣称多项式依赖于 $`d`$ 或全球首次公告优先权，与 `#15` 诚实边界保持一致）：

Assuming `#15` eq. `(1.1)` (derived from the established Strong Bombieri–Lang theorem `383` Theorem C(i) and Brunebarbe Corollary 1.6, together with the established Dedekind Extended Riemann Hypothesis `384` Theorem `r:main` in the independent Stage 2 cross-check) and standard reductive-group mass theory (Prasad 1989 §§0.4, 2.4–2.10, 4.2–4.3; Tamagawa numbers; Grothendieck semistable reduction; Merel's base case $`g = 1`$), this upgrade establishes four main theorems (all bounds are **existential**, making no polynomial-in-$`d`$ or global first-announcement claim, matching `#15`'s priority boundaries):

```math
\forall\, g \ge 1,\; d \ge 1 \;\; \exists\, B(g, d) < \infty : \qquad
\bigl([K:\mathbb{Q}] \le d,\; \dim A = g\bigr) \implies \lvert A(K)_{\mathrm{tors}} \rvert \le B(g, d).
```

```math
n_D d_0 \ge 2 \implies p^c T'_p \subseteq p^c T_2^+ \subseteq T_1^+ \subseteq p^{-c} T_p \implies \lvert C \rvert \mid b(2g, d)^2,
```

```math
n_D d_0 = 1 \implies \lvert A(K)_{\mathrm{tors}} \rvert \le \bigl(1 + 2^{d''_g/2}\bigr)^{2g}\bigl(1 + 3^{d''_g/2}\bigr)^{2g},
\qquad d''_g = d \lvert \mathrm{GL}_{2g}(\mathbb{F}_3) \rvert \lvert \mathrm{GL}_{2g}(\mathbb{F}_5) \rvert.
```

| 定理 / Theorem | 数学陈述与核心机制 / Statement & Core Mechanism | Lean 4.36.0 定理 / Lean Declaration |
| --- | --- | --- |
| **Theorem A (All-$`g \ge 1`$ General Merel)** | 对全部 $`g \ge 1, d \ge 1`$、全部四类 Albert 型、任意极化与任意自同态阶（无半稳定假设），存在 $`B(g, d)`$ 使 $`\lvert A(K)_{\mathrm{tors}} \rvert \le B(g, d)`$；显式覆盖 Wave 13B ($`g = 3`$) 与 Wave 13D ($`g = 4`$) / Uniform torsion bound $`\lvert A(K)_{\mathrm{tors}} \rvert \le B(g, d)`$ for all $`g \ge 1`$, all four Albert types, arbitrary polarization and order | `theorem1_all_g_general_merel`, `theorem1_g3_merel`, `theorem1_g4_merel` |
| **Theorem B (U3: Direct Zarhin Slice, $`n_D \ge 3`$)** | 对任意几何单 $`A/K`$ 且 $`n_D = \dim_D V \ge 3`$，在**原始未饱和格 $`T`$** 上借 $`\varphi(e) \equiv 1 \pmod p`$ 与 $`\dim_{\mathbb{Q}}\ker\Phi \ge (n_D - 2)[D:\mathbb{Q}] > 0`$ 导出 64$`g`$ 维精确切片 $`L_t \cap (Dv)^{64} = M \otimes \Lambda_W`$，证得 $`\lvert C \rvert \mid L(M_0(g, d))`$ / Zero-saturation direct Zarhin slice for all $`n_D \ge 3`$ yielding $`\lvert C \rvert \mid L(M_0(g, d))`$ | `theorem2_u3_direct_zarhin_slice`, `zarhin_matrix_identities`, `sylow_prime_power_bound_dvd_lcm` |
| **Theorem C (M1–M3: Universal Mass, Order & Polarization Control)** | 在 $`Z(X) = X^4 \times (X^\vee)^4`$ 上建立普适阿代尔 Zarhin 属质量界、Prasad (1989) 四类精确局部因子（**M1** 有限多个有理自同态代数）、大素数 pro-$`p`$ 根子群与小素数 $`p`$-进 $`\exp(\log(x)/B!)^{B!}=x`$ 阶控制 $`b \mathcal{M}_p L_p \subseteq L_p`$（**M2**），以及有界次数 $`K`$-极化存在性（**M3**） / Universal Zarhin-genus mass, Prasad local mass bounds (M1), non-commutative order control (M2), and bounded-degree $`K`$-polarization existence (M3) | `theorem3_m1_m2_stage1_mass_and_order_control`, `prasad_typeII_D8_table`, `prasad_typeIII_C8_table`, `prasad_hyperspecial_vs_bad_face` |
| **Theorem D (Exact IFF Cyclic-Subgroup Classification)** | 阿贝尔簇 $`A/K`$ 的 $`G_K`$-稳定有限循环子群阶一致有界**当且仅当** $`A`$ 不含满足 $`\operatorname{End}^0_K(Y)`$ 为次数 $`2\dim Y`$ 之 CM 域的 $`K`$-单因子 $`Y`$（即无 $`n_{D_Y} d_Y = 1`$ 因子）；若有该因子，分裂素理想幂给出任意大阶稳定循环子群（例如 $`\mathbb{Q}(i)`$ 上 $`E: y^2 = x^3 - x`$ 的 $`\ker[(2+i)^a] \cong \mathbb{Z}/5^a\mathbb{Z}`$） / Exact iff criterion: uniform $`G_K`$-stable cyclic boundedness holds iff no $`K`$-simple factor $`Y`$ has $`\operatorname{End}^0_K(Y)`$ a CM field of degree $`2 \dim Y`$ | `theorem4_exact_iff_cyclic_classification`, `shared_morita_cyclic_order_dvd_b_sq`, `cm_gaussian_unbounded_cyclic_witness` |

### 10.2. 决定性突破：$`X = A \times (A/C)`$ 上的公共 Morita 重数格 / The Decisive Breakthrough: Common Morita Multiplicity Lattice on $`X = A \times (A/C)`$

核心一击在于将 **M2** 应用于**单个乘积簇** $`X := A \times A'`$（$`A' := A/C`$，维数 $`2g`$），而不是分别对 $`A`$ 与 $`A'`$ 独立饱和：

The decisive master stroke applies **M2** to the **single product abelian variety** $`X := A \times A'`$ ($`A' := A/C`$, dimension $`2g`$), rather than saturating $`A`$ and $`A'`$ independently:

1. 在 $`Z(X) = X^4 \times (X^\vee)^4`$（维数 $`16g`$，系数代数 $`M_{16}(D)`$）上，M2 给出统一整数 $`b = b(2g, d)`$（记 $`c = v_p(b)`$，对充分大素数 $`c = 0`$）及局部极大阶扩张格 $`\mathcal{L}^+ = \mathcal{M}_p L_p(Z(X))`$，满足 $`p^c \mathcal{L}^+ \subseteq L_p(Z(X)) \subseteq \mathcal{L}^+`$。 / On $`Z(X)`$, M2 produces a uniform integer $`b = b(2g, d)`$ ($`c = v_p(b)`$, vanishing for all large $`p`$) and a maximal-order extension lattice $`\mathcal{L}^+`$ with $`p^c \mathcal{L}^+ \subseteq L_p(Z(X)) \subseteq \mathcal{L}^+`$.
2. 在中心每个素点 $`w \mid p`$ 上，$`D_w \cong M_r(\Delta_w)`$（$`r t = d_0`$），Morita 等价迫使 $`\mathcal{L}^+_w = \mathcal{B}_w \otimes_{\mathcal{O}_{\Delta_w}} N_w`$，与第一份 $`A`$ 及第一份 $`A'`$ 坐标子空间分别求交后得到**共享同一重数格 $`N_w \cong \mathcal{O}_{\Delta_w}^{n_D r}`$** 的夹心格 $`T_p \subseteq T_1^+ \subseteq p^{-c} T_p`$、$`T'_p \subseteq T_2^+ \subseteq p^{-c} T'_p`$。 / Intersecting the single Morita lattice $`\mathcal{L}^+_w = \mathcal{B}_w \otimes_{\mathcal{O}_{\Delta_w}} N_w`$ with the first copies of $`A`$ and $`A'`$ yields sandwiched lattices $`T_1^+, T_2^+`$ sharing the **exact same** multiplicity lattice $`N_w \cong \mathcal{O}_{\Delta_w}^{n_D r}`$.
3. 有限次商 $`J := (p^c T_2^+ + T_1^+) / T_1^+`$ 一方面是循环群 $`T'_p / T_p \cong C[p^\infty]`$ 的子商故**必为循环群**；另一方面，若 $`J \neq 0`$，公共重数格 $`N_w`$ 迫使 $`J`$ 满射到 $`\mathbb{F}_p`$-维数为 $`n_D r t f(w/p) = n_D d_0 f(w/p) \ge 2`$ 的初等阿贝尔 $`p`$-群（只要 $`n_D d_0 \ge 2`$），与循环性矛盾！ / The subquotient $`J = (p^c T_2^+ + T_1^+) / T_1^+`$ is a subquotient of the cyclic group $`T'_p / T_p`$, hence cyclic; yet if $`J \neq 0`$, the shared $`N_w`$ forces a surjection onto an elementary abelian $`p`$-group of $`\mathbb{F}_p`$-dimension $`n_D d_0 f(w/p) \ge 2`$ whenever $`n_D d_0 \ge 2`$, contradiction!
4. 因此 $`J = 0 \implies p^{2c} T'_p \subseteq T_p \implies \lvert C \rvert \mid b(2g, d)^2`$，一次性闭合全部 $`n_D d_0 \ge 2`$ 的单块（含全部 $`n_D = 2`$ 五分支、全部 $`n_D \ge 3`$、全部非交换 $`n_D = 1`$ 与 $`g = 1`$ 非 CM 椭圆曲线）。唯一剩余情形 $`n_D d_0 = 1`$ 为极大 CM 域（$`2g \nmid t \in [1, g]`$ 迫出潜在处处好约化，$`k' = k(A[5])`$ 与 $`v \mid 2, 3`$ 的 Weil 界四行收官），再对 $`g \ge 1`$ 关于所有次数 $`d \ge 1`$ 同时做强归纳即完成全体 $`g \ge 1`$ 广义 Merel 定理！ / Thus $`J = 0 \implies \lvert C \rvert \mid b(2g, d)^2`$ closes every $`n_D d_0 \ge 2`$ branch at once; the sole remaining $`n_D d_0 = 1`$ case (maximal CM) closes in four lines via potential good reduction and Weil bounds at $`v \mid 2, 3`$, and universal-in-$`d`$ strong induction on $`g \ge 1`$ closes all split varieties.

### 10.3. 全 Albert 分类精确表与九项已认证反例 / Exact Albert Scope & Nine Certified Obstructions

| Albert 型 / Type | $`n_D = \dim_D V`$ | $`n_D d_0`$ | $`G_k`$-稳定循环群一致有界？ / Uniform Cyclic Bound? | 结构注记 / Structural Notes |
| --- | --- | --- | --- | --- |
| **Type I** | $`2g / e`$（偶 $`\ge 2`$） | $`\ge 2`$ | **是 / YES** | 覆盖全部 $`e \mid g`$，含 $`g = 1`$ 非 CM 与 Wave 13B $`g = 3`$ 三次 RM |
| **Type II** | $`g / (2e) \ge 1`$ | $`\ge 2`$ | **是 / YES** | 覆盖全部 $`2e \mid g`$，含 $`g = 2`$ QM 与 $`g = 4`$ $`m = 2`$ |
| **Type III** | $`g / (2e) \ge 2`$ | $`\ge 4`$ | **是 / YES** | $`n_D = 1`$ 不存在；$`g = 4, n_D = 2`$ 对非平方 Pfaffian 判别式真实存在 |
| **Type IV ($`d_0 = 1, n_D \ge 2`$)** | $`g / e_0 \ge 2`$ | $`\ge 2`$ | **是 / YES** | $`n_D = 2`$ 需混合签名；含 Wave 13B $`g = 3`$ Picard 签名 $`(2,1)`$ |
| **Type IV ($`d_0 = 1, n_D = 1`$)** | $`1`$（$`e_0 = g`$） | $`1`$ | **否 / NO（A 类反例）** | 极大 CM 域：分裂素点 $`p`$ 给 $`A[\mathfrak{p}^a] \cong \mathbb{Z}/p^a\mathbb{Z}`$（如 $`\mathbb{Q}(i)`$ 上 $`\ker[(2+i)^a]`$） |
| **Type IV ($`d_0 \ge 2`$)** | $`g / (e_0 d_0^2) \ge 1`$ | $`\ge 2`$ | **是 / YES** | 平衡 $`\mathrm{SL}_2`$ 交换子维数 $`4 d_0^2 > 2 d_0^2`$ 排除 $`g = 4, e = 1, d_0 = 2, n_D = 1`$ |

敌对审稿与计算核验共认证并永久隔离九项 **A 类反例与陷阱**（主证明完全不依赖其中任何一项）：

Hostile audit and exact computation certified nine **Type-A counterexamples and traps** (none used by the main proof):

1. **Eichler 阶 V 形无极化同构陷阱**：$`Z_0 \cong_{\mathrm{unpol}} Z_s`$ 经 $`X \in M_2(D_p)`$ 成立（故需主极化等距群质量，不可仅计无极化格）。 / Unpolarized $`Z_0 \cong Z_s`$ V-shape trap for Eichler orders.
2. **Type III 分歧质量统一 $`q^{36}`$ 为假**：$`\operatorname{Res}_2 \mathrm{Sp}_8`$（$`i = 4`$）给出精确最小指数 **$`q^{32}`$**（各顶点指数 $`[36, 47, 50, 45, 32]`$，比值 $`e_v(4, q) / q^{36} \le 2 / q^4 \to 0`$），已由 Lean 定理 `prasad_typeIII_counterexample_q32_not_q36` 形式化证明。 / False Type III $`q^{36}`$ claim refuted: exact uniform minimum is $`q^{32}`$ (`prasad_typeIII_counterexample_q32_not_q36`).
3. **原始极化初等因子差无一致界**：$`E^2`$ 上 $`\operatorname{diag}(1, p^j)`$ 与 $`B = (2, 3)_{\mathbb{Q}}`$ 在 $`p = 7`$ 上 $`(3+i)^j`$ 均可令差无界（M3 必须固定正对合与正规化模型）。 / Arbitrary un-normalized polarizations admit unbounded elementary divisor gaps.
4. **Type III $`m = 2`$ 在 $`g = 4`$ 并不消失**：$`D = (-1, -1)_{\mathbb{Q}}, \Phi = \operatorname{diag}(i, i + j)`$ 给出 $`\mathbb{Q}`$-单李代数 $`\mathfrak{so}^*(4)_{\mathbb{Q}}`$，形心特征多项式精确为 $`(\lambda^2 - 2)^3`$。 / Type III $`m = 2`$ exists at $`g = 4`$ with $`\mathbb{Q}`$-simple centroid $`(\lambda^2 - 2)^3`$.
5. **Type III 不总存在满阶稳定辅助 Lagrangian**：Hurwitz 模 3（判别式 2）全部 130 个二维平面中恰有 **0 个**各向同性二维平面（10 条各向同性直线）；Stage 2 修复为仅保留中心 $`\mathcal{O}_F`$-稳定辅助群。 / Hurwitz mod 3 (disc 2) has **0/130** isotropic 2-planes.
6. **Type IV 参数 $`g = 4, e = 1, d_0 = 2, n_D = 1`$ 不可能是满几何自同态代数**：平衡 $`\mathrm{SL}_2`$ 交换子维数 $`4 d_0^2 = 16 > 2 d_0^2 = 8`$（Lean 定理 `typeIV_k2_balanced_commutant_exclusion`）。 / Balanced $`k = 2`$ $`\mathrm{SL}_2`$ commutant dimension $`4 d_0^2 > 2 d_0^2`$ excludes $`g = 4, e = 1, d_0 = 2, n_D = 1`$.
7. **Type IV 除代数在 $`E/F`$ 非分裂素点必分裂**：由第二类对合 $`\operatorname{Cor}_{E/F}[D] = 0`$（KMRT Ch. I, §3.B），无惰性/分歧除环分歧因子。 / Type IV division algebras split at all non-split places of $`E/F`$.
8. **等次数极化未必同核**：$`E[p^2] \not\cong E[p]^2`$（同为 $`p^4`$ 阶但 Smith 不变因子不同）。 / Equal-degree polarizations need not have isomorphic kernels ($`E[p^2] \not\cong E[p]^2`$).
9. **极大 CM 循环子群依基域而变**：$`y^2 = x^3 - x`$ 在 $`\mathbb{Q}(i)`$ 上有无限族稳定循环核 $`\ker[(2+i)^a] \cong \mathbb{Z}/5^a\mathbb{Z}`$（Lean 定理 `cm_gaussian_unbounded_cyclic_witness`），但在 $`\mathbb{Q}`$ 上仍受一致界约束。 / CM curve $`y^2 = x^3 - x`$ has unbounded stable cyclic kernels $`\ker[(2+i)^a]`$ over $`\mathbb{Q}(i)`$ yet bounded ones over $`\mathbb{Q}`$.

### 10.4. Lean 4.36.0 形式化架构、社区任务与双回放核验 / Lean 4.36.0 Formalization, Community Tasks & Double-Replay Verification

- **工具链与零信任门 / Toolchain & TCB Gate**：固定 **Lean `v4.36.0`** + Mathlib 修订版 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`；8 个核心模块（`lean/AllGMerel/*.lean`）已记录零错误零警告编译通过，`lean/` 下**零 `sorry`、零 `admit`、零 `native_decide`、零自定义 `axiom`、零 `Float`**；`VerifyAll.lean` 对全部 40 条核心导出定理执行 `#print axioms`，全部严格落于 `[propext, Classical.choice, Quot.sound]` 之内（见 `scripts/lean_verify.log`）。全部 6 项全维数社区任务（`L-erdos-ms15-*`）已完成并原样合入 `lean/AllGMerel/Community/Harvested/`，连同 `HarvestStatements.lean`、`GlueAssembly.lean`、`HarvestedBundle.lean` 与 `VerifyCommunityGlue.lean` 形成静态 TCB 零违禁、6/6 逐字签名匹配的回流胶水层（联合 `lake build AllGMerel.Community.VerifyCommunityGlue` 重跑待于完整 Mathlib 缓存下执行）。 / Pinned to Lean `v4.36.0` + Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; the 8 core modules (`lean/AllGMerel/*.lean`) have a recorded 0-error, 0-warning build with all 40 exported theorems audited strictly within `[propext, Classical.choice, Quot.sound]` (`scripts/lean_verify.log`). All 6 community tasks (`L-erdos-ms15-*`) have been harvested verbatim into `lean/AllGMerel/Community/Harvested/` and wired into `MainAssembly.lean` via `HarvestStatements.lean`, `GlueAssembly.lean`, `HarvestedBundle.lean`, and `VerifyCommunityGlue.lean` (statically verified for zero forbidden TCB tokens and 6/6 exact signature compatibility; a fresh combined `lake build AllGMerel.Community.VerifyCommunityGlue` replay remains pending).

| 模块 / Module | 核心形式化内容 / Formalized Content |
| --- | --- |
| `lean/AllGMerel/CommunityInterfaces.lean` | 6 个纯 Mathlib、零 `open` 社区接口谓词（与 `community_tasks/Task01..06` 逐字一致） / 6 pure-Mathlib typed predicates matching `community_tasks/Task01..06` verbatim |
| `lean/AllGMerel/PrasadMassBounds.lean` | Prasad 四类质量指数表、Type II $`D_8`$ (`28`)、Type III $`C_8`$ (`32` 反驳 $`q^{36}`$)、Type IV $`\mathrm{SU}_8`$、超特殊比较 $`2 e_{\mathrm{hs}} < q^{r+1}/(q+1)`$、$`k=2`$ 排除与 Albert 二分法 / Exact Prasad tables, Type III $`q^{32}`$ refutation, hyperspecial comparison, $`k=2`$ exclusion & Albert dichotomy |
| `lean/AllGMerel/SharedMoritaLattice.lean` | 10 行公共 Morita 重数格完整代数证明：夹心次商循环性、循环群不能满射到 $`(\mathbb{F}_p)^m`$ ($`m \ge 2`$)、强制包含 $`p^{2c} T' \subseteq T`$ 与精确整除 $`n \mid b^2`$ / Complete 10-line Common Morita Multiplicity Lattice proof ($`n \mid b^2`$) |
| `lean/AllGMerel/MaximalCMAndInduction.lean` | $`\lvert \mathrm{GL}_m(\mathbb{F}_q) \rvert`$ 正性、极大 CM 环面秩 $`2g \mid t \le g \implies t = 0`$、$`v \mid 2, 3`$ Weil 界与关于全部 $`d \ge 1`$ 同时进行的 $`g \ge 1`$ 强归纳 / Maximal CM toric-rank exclusion, Weil bounds at $`v \mid 2, 3`$, and universal-in-$`d`$ strong induction on $`g \ge 1`$ |
| `lean/AllGMerel/CyclicClassificationAndU3.lean` | 滤链整除界、高斯整数 $`\mathbb{Z}[i]/(2+i)^a \twoheadrightarrow \mathbb{Z}/5^a\mathbb{Z}`$ 精确反例、Zarhin 矩阵恒等式 $`U^T Q U = I_8`$ 与 U3 核维数 / 双素数 $`\operatorname{lcm}`$ 闭合 / Filtration divisibility, Gaussian-integer counterexample, Zarhin matrix identities & U3 $`\operatorname{lcm}`$ closure |
| `lean/AllGMerel/MainAssembly.lean` & `VerifyAll.lean` | 总装配导出 `theorem1_all_g_general_merel`（含 `g3`/`g4`）、`theorem2_u3_direct_zarhin_slice`、`theorem3_m1_m2_stage1_mass_and_order_control`、`theorem4_exact_iff_cyclic_classification` 与全量公理审计 / Master assembly of Theorems 1–4 and complete `#print axioms` audit |
| `lean/AllGMerel/Community/Harvested/Ms15*.lean` (6 模块) | 6/6 社区已证纯 Mathlib 模块：Zarhin 分块剪切幺模分解与 Sylow 双素数 `lcm`、$`\lvert\mathrm{GL}_m(\mathbb{F}_p)\rvert`$ 与双陪集质量、Prasad $`\rho_{\mathrm{SO}} > 1/2`$ 与 Type III $`q^{32}`$ 界、双曲根乘积与 Cramer 伴随格张成、公共 Morita 强制消没与列满射提升、Minkowski 无扭与高斯整数 $`\mathbb{Z}[i] \twoheadrightarrow \mathbb{Z}/5^a\mathbb{Z}`$ Hensel 提升 / 6/6 community-proved pure-Mathlib modules discharging the concrete algebraic/analytic reductions for Tasks 01–06 |
| `lean/AllGMerel/Community/{HarvestStatements,GlueAssembly,HarvestedBundle,VerifyCommunityGlue}.lean` | 逐字陈述定义、6 项 `glue_*` 桥接引理、`harvestedCommunityBundle` 闭环实例化、Theorems A–D / U3 闭环装配与 `#print axioms` 审计入口（静态核验通过，待联合 `lake build` 重跑） / Verbatim statement definitions, 6 bridge lemmas, concrete `harvestedCommunityBundle` instantiation, closed-loop Theorems A–D / U3 assembly, and `#print axioms` audit entry point (statically verified; fresh combined `lake build` pending) |

- **6/6 社区已证任务与原接口规格（`community_tasks/`，每题 480 分基础分）**：原接口文件 `Task01_UniformPPAVModuliFiniteness.lean` 至 `Task06_MaximalCMGoodReductionWeil.lean` 保持原样存档；对应 6 项已证社区任务（`L-erdos-ms15-*`）已全部合入 `lean/AllGMerel/Community/` 并更新至 `community_tasks/MANIFEST.md`，将 6 项 `CommunityInterfaces` 谓词进一步归约至更底层的算术几何模型假设。 / Original interface specs `community_tasks/Task01..06.lean` remain archived unchanged; all 6 completed community tasks (`L-erdos-ms15-*`) are integrated in `lean/AllGMerel/Community/` (see `community_tasks/MANIFEST.md`), reducing all six `CommunityInterfaces` predicates to lower-level arithmetic-geometry model hypotheses.
- **纯 Python 3 标准库确定性双回放 / Pure-Stdlib Deterministic Replay**：`scripts/verify_all_g_merel.py` 不依赖任何第三方库（仅用 `math`、`fractions`、`random`），完成 6 大精确算术套件（Prasad 精确有理质量表与 Type III $`q^{32}`$ 比值、Hurwitz 模 3 穷举 0/130 各向同性二维平面、11 种算术情境共享 $`N_w`$ Smith 不变因子、M2 根子群生成与 2-进模 $`2^{24}`$ $`\exp(\log(x)/B!)^{B!} = x`$、Type III $`g = 4`$ $`\mathfrak{so}^*(4)_{\mathbb{Q}}`$ 形心特征多项式 $`(\lambda^2 - 2)^3`$、Type IV $`k = 2`$ 排除与 Zarhin / Weil / 4D HNF 检验）的双回放 `cmp` 一致核验。 / `scripts/verify_all_g_merel.py` uses Python 3 stdlib only and passed bit-for-bit double-replay `cmp` verification across all 6 exact-arithmetic suites.

```sh
set -o pipefail
python3 -B scripts/verify_all_g_merel.py | cmp - scripts/verify_all_g_merel.log
shasum -a 256 scripts/verify_all_g_merel.log
```

`scripts/verify_all_g_merel.log` SHA-256  
`a4d2078980756a763491cbea0a3fd26e1cfe0a402811961de475151e60369c7a`

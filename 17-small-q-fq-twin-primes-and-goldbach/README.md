# 全特征小有限域多项式孪生素数与二元 Goldbach 一致界，及固定三元域谱论、指数两点 Chowla 与等次数 `1+1` / Uniform Twin Primes and Binary Goldbach over Small Finite Fields, and Fixed-$`q = 3`$ Spectral Bounds, Exponential Chowla, and Equal-Degree `1+1`

本稿在奇特征、特征二与固定素域 $`q = 3`$ 上系统推进有限域多项式环 $`\mathbb{F}_q[T]`$ 孪生素数、二元 Goldbach 与指数两点 Chowla 问题：（1）**Theorem I（奇特征全素数幂与素域一致纪录）**：对每个固定奇素数幂 $`q \ge 1{,}511`$（含素域 $`q = 1{,}511`$ 及 $`3^7 = 2{,}187, 5^5 = 3{,}125, 7^4 = 2{,}401, 11^4 = 14{,}641, 13^3 = 2{,}197`$，实数充分门槛 $`p \ge 5`$ 为 $`1{,}508`$、$`p = 3`$ 为 $`1{,}758`$），以统一指数 $`\delta = 10^{-7}`$ 证得孪生素数与二元 Goldbach 的一致幂省渐近（较 Meng Tong `2612.01293v1` 压低 **`33.1×`**，较 Lichtman `2612.01398v1` 压低 **`15,800×`**）；并对每个奇 $`q \ge 249{,}811`$（覆盖 $`3^{12}`$）证得 $`O_q(q^{23n/24})`$（较 Meng Tong 压低 **`40,000×`**，较 Gou–Wang–Xu `2611.18825v1` 压低 $`10^{194}\times`$），同步量化纯导数纤维 Engine 2A 的 $`4p^2`$ 结构下界；（2）**Theorem II（特征二 $`q = 2^a \ge 2^{12} = 4{,}096`$ 一致纪录与全部四种 Goldbach 表述 `G1–G4`）**：将 Conn (`2612.01091v1`) 的 $`2^{19}`$ 壁垒压低 **`128×`** 至 $`2^{12}`$（$`\delta = 10^{-9}`$），统一覆盖孪生素数 `G1` 与全部四种特征二 Goldbach 表述 `G1–G4`，含自包含迹切片引理 2、不依赖引理 2 的 $`q \ge 2^{13}`$ 备份、二次纤维对数 Betti 界（引理 1）与无条件消失 Type-A 反例、$`\mathbb{F}_4`$ 两极点双投影纯重 2 证明，以及固定 $`q = 2`$ 的 $`O(n^3 2^{3n/2-m})`$ 例外界（定理 C）、`WDS` 陪集素性反例和基于 Du (`2612.01386v1`) 的双长项短互补角删去推论；（3）**Theorem III（固定 $`q = 3`$ 零 Betti 奇异掩码 Hankel 四圈幂省、精确 $`m = 5`$ 净谱与 Bruhat–Tits 障碍）**：将裸高斯权升级为奇异掩码 $`\Delta_K`$ 与变停时 $`w_{J_K}\Delta_{J_K}`$，无条件零 Betti 证得 $`Q^{-4} T_4 \le 3^{-2K/15 + o(K)}`$（$`2K - 2 \le h`$，半程给 $`T_4 \ll Q^{4 - 1/15 + o(1)}`$）与目标平均半程退相关 $`3^{-h + o(h)}`$；由 Cauchy–Binet 恒等式阐明全部偶滞后振荡；证得 $`m = 5, n = 6, D = 1`$ 的精确净谱 $`M_1 \in \{192, 196\}`$ 与 Bruhat–Tits 第 2 步 $`D_2 \neq 2`$ 证伪；（4）**Theorem IV（固定 $`\mathbb{F}_3[T]`$ 指数两点 Chowla 与 $`18(d+e) \le (1-\eta)n`$，2026-12-15 增补）**：任意酉加性特征扭转下的宏观双除数指数消去与逐点两点 Möbius / Liouville Chowla（独立公开仓库 [`fq-char3-exp-two-point-chowla`](https://github.com/OurGoldbachProofs/fq-char3-exp-two-point-chowla)）；（5）**Theorem V（固定 $`\mathbb{F}_3[t]`$ 等次数 `1+1` 与孪生素式双侧千分之一界，2026-12-15 就地归档于手稿）**：在 Sihan Chen (`hexagon:2612.01695v1`) 框架上完成四铰链独立换席复核与等次化，并引入**平方前固定公共因子引理（$`v + 2u - \ell \le (1-\delta)N`$）**、共享并集平方筛 $`W_H`$、分段自适应双中心（$`c_B = 159/400`$）与光滑 $`C^2`$ 半次样条截断，一致认证固定 $`\mathbb{F}_3[t]`$ 等次数二元强哥德巴赫 $`X + Y = F`$ 与非零移位孪生素式 $`Y - X = F`$（含 $`F = 1`$）落于 **`[0.999049, 1.000951]`**（相对误差 $`\le 951/10^6 < 10^{-3}`$）。**证据为纸面证明稿与纯标准库零浮点确定性双回放（现有 39 页 PDF 涵盖 Theorems I–III；Theorems IV–V 归档于 `MANUSCRIPT.md` 与 `scripts/verify_f3_equal_deg_1p1.py`，暂不另写独立论文），未经独立同行评议。**

This folder establishes sharp uniform small-$`q`$ thresholds for Twin Primes and Binary Goldbach over $`\mathbb{F}_q[T]`$ across all characteristics, together with fixed-$`q = 3`$ masked Hankel spectral bounds, exponential two-point Chowla, and an equal-degree `1+1` / twin-prime window below $`0.1\%`$: (1) **Theorem I (All-Odd & Prime-Field World Record)**: uniform power-saving asymptotics ($`\delta = 10^{-7}`$) for all odd $`q \ge 1{,}511`$ (**`33.1×`** below Meng Tong `2612.01293v1` and **`15,800×`** below Lichtman `2612.01398v1`) and $`O_q(q^{23n/24})`$ for all odd $`q \ge 249{,}811`$; (2) **Theorem II (Characteristic-2 $`q = 2^a \ge 2^{12} = 4{,}096`$ & G1–G4)**: cuts Conn (`2612.01091v1`) by **`128×`**, plus Trace-Slice Lemma 2, $`q \ge 2^{13}`$ backup, quadratic-fiber Betti Lemma 1, and fixed-$`q = 2`$ Theorem C; (3) **Theorem III (Fixed-$`q = 3`$ Zero-Betti Masked Hankel $`T_4`$, Exact $`m = 5`$ Spectrum, & Bruhat–Tits Obstructions)**: unconditional $`T_4 \ll Q^{4 - 1/15 + o(1)}`$ and exact Step-2 refutation; (4) **Theorem IV (Fixed-$`\mathbb{F}_3[T]`$ Exponential Two-Point Chowla & $`18(d+e) \le (1-\eta)n`$)**: archived in companion repository [`fq-char3-exp-two-point-chowla`](https://github.com/OurGoldbachProofs/fq-char3-exp-two-point-chowla); and (5) **Theorem V (Fixed-$`\mathbb{F}_3[t]`$ Equal-Degree Strong Goldbach `1+1` & Twin Primes in `[0.999049, 1.000951]`, archived 2026-12-15 in `MANUSCRIPT.md`)**: building on Sihan Chen (`hexagon:2612.01695v1`) with equal-degree adaptation, a new **Pre-Squaring Fixed-Common-Factor Lemma** ($`v + 2u - \ell \le (1-\delta)N`$), shared-union square-sieve $`W_H`$, piecewise adaptive dual centers ($`c_B = 159/400`$), and an Appendix A $`C^2`$ cubic-spline boundary strip removing the $`1/\varepsilon`$ singularity, certifying uniform relative error $`\le 951/10^6 < 1/1000`$ for both $`X + Y = F`$ and $`Y - X = F`$ (including exact twin primes $`F = 1`$). **The 39-page PDF covers Theorems I–III; Theorems IV–V are archived in `MANUSCRIPT.md` and pure-stdlib zero-float script `scripts/verify_f3_equal_deg_1p1.py` (no separate paper drafted yet). None of the results has undergone independent peer review.**

[英文论文 / PDF (Theorems I–III, 39 pp)](paper/main.pdf) · [LaTeX](paper/main.tex) · [中文纸笔手稿 / Chinese notebook (Theorems I–V)](MANUSCRIPT.md) · [核验脚本 I–III](scripts/verify.py) · [核验脚本 V (`q=3` 等次 `1+1`)](scripts/verify_f3_equal_deg_1p1.py) · [回放日志 V](scripts/verify_f3_equal_deg_1p1.log)

## 主要结果 / Main results

```math
\sum_{F \in \mathcal{M}_n} \Lambda(F)\Lambda(D + \sigma F)
= q^n \mathfrak{S}_q(D) + O_q\!\left(q^{(1-\delta)n}\right)
\quad
\begin{cases}
\text{odd } q \ge 1{,}511 \;\; (\delta = 10^{-7}),\;\; q \ge 249{,}811 \;\; (\delta = 1/24), \\
\text{char } 2:\; q = 2^a \ge 2^{12} = 4{,}096 \;\; (\delta = 10^{-9},\; \text{G1–G4}),
\end{cases}
```

```math
Q^{-4} T_4(\Delta_K) \le 3^{-2K/15 + o(K)}, \qquad
Q^{-4} T_4(w_{J_K} \Delta_{J_K}) \le 3^{-2K/15 + o(K)} \qquad (q = 3,\; 2K - 2 \le h).
```

```math
\limsup_{N\to\infty}\ \sup_{\substack{\lambda = \pm 1 \\ F \in \mathcal{F}_{N,\lambda}}}
\left|\frac{N^2 G_\lambda(F)}{3^N \mathfrak{S}_3(F)} - 1\right|
\le \frac{951}{10^6} < \frac{1}{1000}
\qquad \bigl(q = 3,\; X + \lambda Y = F,\; X, Y \in \mathcal{P}_N\bigr).
```

| 结果 / Result | 核心陈述与边界 / Core statement and scope | 证明位置与证据 / Proof & evidence |
| --- | --- | --- |
| **Theorem I** · 奇特征一致世界纪录 | 全部固定奇素数幂 $`q \ge 1{,}511`$（含素域 $`1{,}511`$ 与 $`3^7, 5^5, 7^4, 11^4, 13^3`$）达 $`\delta = 10^{-7}`$；$`q \ge 249{,}811`$（含 $`3^{12}`$）达 $`\delta = 1/24`$，一致覆盖孪生素数与二元 Goldbach；附纯导数纤维 Engine 2A 对比与通用双次数 $`(1,1)`$ 审计 / Uniform Twin Primes & Goldbach for all odd $`q \ge 1{,}511`$ ($`\delta = 10^{-7}`$) and $`q \ge 249{,}811`$ ($`\delta = 1/24`$), plus Pellet 2A comparison | [PDF Part I](paper/main.pdf) · [手稿 / Notebook §§1–4](MANUSCRIPT.md) |
| **Theorem II** · 特征二 $`q \ge 2^{12}`$ 与 `G1–G4` | 全部 $`q = 2^a \ge 2^{12} = 4{,}096`$（$`128\times`$ 低于 Conn $`2^{19}`$）一致覆盖 `G1–G4`（$`\delta = 10^{-9}`$）；含迹切片引理 2、免引理 2 的 $`q \ge 2^{13}`$ 备份、二次纤维对数 Betti 引理 1 与反例、$`\mathbb{F}_4`$ 两极点纯重 2 证明、移动移位 Chowla（$`a \ge 9`$）、固定 $`q = 2`$ 定理 C 与 Du 双长角推论 / Uniform char-2 G1–G4 for $`q \ge 2^{12}`$, Trace-Slice Lemma 2, $`q \ge 2^{13}`$ backup, quadratic-fiber Betti Lemma 1 & counterexamples, fixed-$`q = 2`$ Thm. C & Du corner deletion | [PDF Part II](paper/main.pdf) · [手稿 / Notebook §§5–6](MANUSCRIPT.md) |
| **Theorem III** · 固定 $`q = 3`$ 掩码 Hankel 与谱障碍 | 无条件零 Betti 奇异掩码与变停时 $`Q^{-4} T_4 \le 3^{-2K/15 + o(K)}`$（$`2K - 2 \le h`$）；目标平均半程退相关 $`3^{-h + o(h)}`$；Cauchy–Binet 滞后恒等式；$`m = 5, n = 6, D = 1`$ 精确证书 $`M_1 \in \{192, 196\}`$ 与 $`D = 1`$ 钩层不可约性 + $`\mathrm{SL}_2`$ 反模型；Haar Fredholm 行列式与第 2 步 $`D_2 \neq 2`$ Type-A 证伪 / Zero-Betti masked Hankel $`T_4 \ll Q^{4-1/15+o(1)}`$, target-averaged decorrelation, Cauchy–Binet lag identity, $`m = 5`$ cert $`M_1 \in \{192, 196\}`$, & Bruhat–Tits Step-2 Type-A refutation | [PDF Part III](paper/main.pdf) · [手稿 / Notebook §§7–9](MANUSCRIPT.md) |
| **Theorem IV** · 固定 $`\mathbb{F}_3[T]`$ 指数两点 Chowla | 任意酉加性特征扭转下 $`18(d+e) \le (1-\eta)n`$ 宏观双除数指数消去、逐点指数两点 Möbius / Liouville Chowla、单行四分支与四项 Selberg 筛 $`O((\log n/n)^4)`$、小斜率非比例线性型指数消去与保留矩阵 $`2 \to 2`$ 范数幂省 / Exponential twisted two-point Möbius & Liouville Chowla over $`\mathbb{F}_3[T]`$, $`18(d+e) \le (1-\eta)n`$, four-branch & four-term Selberg sieve, and small-slope linear forms | [手稿 / Notebook §10](MANUSCRIPT.md) · [伴随独立仓](https://github.com/OurGoldbachProofs/fq-char3-exp-two-point-chowla) |
| **Theorem V** · 固定 $`\mathbb{F}_3[t]`$ 等次数 `1+1` 与孪生素式千分之一界 | 统一覆盖等次数二元强哥德巴赫 $`X + Y = F`$ 与非零移位素数对 $`Y - X = F`$（含精确孪生素式 $`F = 1`$），相对误差一致 $`\le 951/10^6 < 10^{-3}`$（双侧窗口 **`[0.999049, 1.000951]`**）；含平方前固定公共因子引理 $`v + 2u - \ell \le (1-\delta)N`$、共享并集平方筛 $`W_H`$、分段自适应双中心 $`c_B = 159/400`$ 与消除 $`1/\varepsilon`$ 奇点的光滑 $`C^2`$ 样条带 / Uniform equal-degree $`\mathbb{F}_3[t]`$ binary Goldbach & Twin Primes within **`[0.999049, 1.000951]`** ($`\le 951/10^6 < 10^{-3}`$) via pre-squaring common-factor lemma, shared-union $`W_H`$, adaptive dual centers, & $`C^2`$ spline strip | [手稿 / Notebook §§11–12](MANUSCRIPT.md) · [脚本 V](scripts/verify_f3_equal_deg_1p1.py) · [日志 V](scripts/verify_f3_equal_deg_1p1.log) |
| **确定性核验 / Verification** | 纯标准库零浮点双套脚本：`scripts/verify.py` 覆盖 Theorems I–III；`scripts/verify_f3_equal_deg_1p1.py` 经 AST 零浮点审计验证 Theorem V 有限 $`\mathbb{F}_3[t]`$ 恒等式（176 行、960 次 $`L`$ 恢复、20 个零分子碰撞）、77,688 格纯整数向外取整求积与 $`C^2`$ 样条精确全变差 | [脚本 I–III](scripts/verify.py) · [日志 I–III](scripts/verify.log) · [脚本 V](scripts/verify_f3_equal_deg_1p1.py) · [日志 V](scripts/verify_f3_equal_deg_1p1.log) |

**诚实边界与优先权界定 / Honest boundaries & priority scope**　（1）固定 $`\mathbb{F}_3[t]`$ 等次数 `1+1` 与孪生素式从 **`[0.999049, 1.000951]`** 闭合至精确渐近 **`1 + o(1)`** 及有效起始次数 $`N_0`$ 仍开放；其余小奇特征 $`5 \le q \le 729`$（等次数精确渐近）与特征二 $`q \le 2^{11}`$ 仍开放。（2）固定 $`q = 3`$ 全深度 $`T_4 \ll Q^{4 - \delta}`$、固定 $`q = 2`$ 逐目标 Goldbach 与整数逐点 `1+1` 仍为开放 Type-B 问题。（3）文献检索更新至 `2026-12-15`（对照 Sawin–Shusterman 2022、Sawin *Acta Math.* 2024、Gou–Wang–Xu `2611.18825v1`、Conn `2612.01091v1`、Wang–Du–Song `2612.01205v1`、Meng Tong `2612.01293v1`、Changlong Du `2612.01386v1`/`2612.01583v1`/`2612.02006v1`、Lichtman `2612.01398v1` 与 Sihan Chen `2612.01695v1`）；特征二全域 Chowla 至 $`q = 2`$ 归功于 Du `2612.01386v1`，奇特征相邻次数 $`(n, n-1)`$ 临界多项式框架归功于 Sihan Chen `2612.01695v1`。 / Closing equal-degree $`\mathbb{F}_3[t]`$ `1+1` & Twins from `[0.999049, 1.000951]` to exact `1 + o(1)`, effective $`N_0`$, odd $`5 \le q \le 729`$ exact asymptotics, char-2 $`q \le 2^{11}`$, full-depth $`q = 3`$ $`T_4 \ll Q^{4-\delta}`$, and integer `1+1` remain open Type-B problems. Literature cutoff updated to `2026-12-15`; char-2 Chowla down to $`q = 2`$ is credited to Du `2612.01386v1` and the unequal-degree odd-char critical-polynomial framework to Sihan Chen `2612.01695v1`.

## 研究背景与证明方法 / Context and proof method

- **奇特征核心引擎（Theorem I）**：先展开 $`\Lambda(G)`$ 再非对称 $`\beta`$-拆分 $`\Lambda(F)`$，将 Goldbach 次首项约束转移至单 $`\mu`$ 进程并用显式 étale 边界邻域证明（引理 4.1）；绕过通用双次数 $`(1,1)`$ Bézout 地板，用混合特征 DVR 有序根拉回算精确 sign-isotypic Chern 类 $`(1-x)^{n-3}`$ 给出高次 Betti 界（引理 3.1）；去位移互素约束后以无指标 $`\mathbb{F}_2`$ Koszul 外幂复形给出自包含消失比较（引理 5.1）；对低次采用 Hasse 导数不可分重根预算与插值/超插值双区切片（在余维 $`2t`$ 子空间 $`W_{h_0}`$ 中消去 $`2t`$ 条冗余方程得精确预期余维 $`c + e_0`$），最后借逐点 Gysin 超平面删除与 $`q > q_0`$ 斜率放大完成四个锚点认证。
- **特征二核心引擎（Theorem II）**：用双段 Sawin Lemma 8.15（$`\Lambda`$ 接无 $`2^k`$ 损耗的 $`\mu`$）加自包含迹切片引理 2（étale 边界乘积 + 对称幂特征循环推前计数）越过 Conn 的 $`y < 1/2`$ 瓶颈；双长项仅凭 Bounds 1/3/4 全覆盖例外多胞体（免 Fourier 补全与固定 $`h`$ 限制），以三条显式大整数证书认证 $`q \ge 2^{12}`$；另证二次纤维对数 SNC/Segre Betti 引理 1、两类 Type-A 反例、$`\mathbb{F}_4`$ 双投影纯重 2，以及固定 $`q = 2`$ 的定理 C 与 Du 双长角删去推论。
- **固定 $`q = 3`$ 核心引擎（Theorems III–V）**：（Theorem III）借有理分式参数化 $`\Delta_k = (-1)^{\binom{k}{2}}(u/P)_2`$、乘性二次 Gauss 和配函数域 RH、三倍指标折叠引理与深单位乘法线性化，无条件零 Betti 证得奇异掩码与变停时 $`T_4 \ll Q^{4 - 1/15 + o(1)}`$，并以 Cauchy–Binet 恒等式与 8 态 Haar Fredholm 行列式钉死第二步 $`D_2 \neq 2`$ 障碍；（Theorem IV）以 Frobenius 打包、Wronskian 叉积、Adolphson–Sperber 非退化二维 Laurent 环面界、两群素见证方差与限缩至 $`\ker(\phi)`$ 的带扭转合数模 Burgess 估计证得固定 $`\mathbb{F}_3[T]`$ 指数两点 Chowla 与 $`18(d+e) \le (1-\eta)n`$；（Theorem V）在等次数化临界多项式框架中引入**平方前固定公共因子引理**（在 $`(L, A)`$ 做 Cauchy 前固定公共因子 $`L`$，将 §18 的 $`v+2u<1`$ 推至 $`v+2u-\ell \le (1-\delta)N`$）、广义奇长度删除、共享并集平方筛 $`W_H`$、分段自适应双中心 $`c_A(I), c_B = 159/400`$ 与消除 $`1/\varepsilon`$ 奇点的附录 A 光滑 $`C^2`$ 样条截断，将固定 $`\mathbb{F}_3[t]`$ 等次数 `1+1` 与孪生素式一致认证在 **`[0.999049, 1.000951]`**。

## 构建与核验 / Build and verification

本目录 `scripts/verify.py` 完全使用 Python 3 标准库编写（零第三方依赖、零外部路径、零时间戳），已已完成独立双回放 `cmp` 逐字节一致校验（断言全开启，0 警告）。LaTeX 预印本经 `latexmk` / `pdflatex` 零报错、零警告、零溢出框编译为 39 页 PDF。 / `scripts/verify.py` uses pure Python 3 standard library only (zero third-party packages, zero external paths, zero timestamps) and passed independent double-replay `cmp` verification with assertions enabled. The LaTeX preprint compiled cleanly to 39 pages with zero errors, zero warnings, and zero overfull boxes.

```sh
(cd paper && latexmk -pdf -interaction=nonstopmode main.tex)
set -o pipefail
python3 -B scripts/verify.py | cmp - scripts/verify.log
python3 -I -B scripts/verify_f3_equal_deg_1p1.py | cmp - scripts/verify_f3_equal_deg_1p1.log
shasum -a 256 scripts/verify.log scripts/verify_f3_equal_deg_1p1.log
```

首次生成基准日志的命令如下（复核时请运行上方 `cmp` 比对命令）： / Commands used to generate the baseline logs (use the `cmp` commands above to verify against them):

```sh
python3 -B scripts/verify.py > scripts/verify.log
python3 -I -B scripts/verify_f3_equal_deg_1p1.py > scripts/verify_f3_equal_deg_1p1.log
```

`scripts/verify.log` SHA-256  
`4f18ff4f7e1cc0f2019e85f9ff2ab62834682e1df262512450135aad2d9209b3`

`scripts/verify_f3_equal_deg_1p1.log` SHA-256  
`6e527eff3b1aef0c8dfe290bf5a6b214f8ff7b2252f3bb9f8b62c84499d02ad3`

- **核验范围 / Verification scope**：
  - **Part 1（奇特征 Q1）**：$`10^{44}`$ 精确有理外包区间认证全部 4 个 2B 锚点（$`1{,}508 \to 1{,}511`$、$`1{,}758 \to 3^7`$、$`249{,}804 \to 249{,}811`$、$`372{,}899 \to 3^{12}`$）与 9 个奇素数 Engine 2A 临界区间；968 组引理 3.1 循环指标与 Euler Chern 类恒等式；$`\mathbb{F}_3[T]`$（$`n = 3`$）全枚举 368 组孪生 + 1,593 组 Goldbach 除子盒。
  - **Part 2（特征二 Q2）**：Theorem II 三条大整数证书、$`a = 11`$ 全局包络壁垒、$`a = 12`$（Bounds 1/3/4）与 $`a = 13`$ 备份（Bounds 1–5）网格多胞体全覆盖审计、重根必要性反例（$`l = 2, 3, 4`$）、$`\mathbb{F}_4`$ 平行对（精确和 8）、$`E_{\mathrm{quad}}(2) \approx 12.69836`$、$`\mathbb{F}_4`$ 特征多项式精确分解、$`\mathbb{F}_4`$ 小次 Goldbach 全枚举与 `WDS` 陪集素性反例。
  - **Part 3（固定 $`q = 3`$ Q3）**：$`k = 1..5`$ 全部 3、27、243、2,187、19,683 个精确 $`\mathbb{Z}[\zeta_3]`$ Hankel DFT 频率与乘性二次 Gauss 因子逐一比对；$`d = 4, 6, 8`$ 全部 54、486、4,374 个平方自由首一多项式 Cauchy–Binet 恒等式；$`m = 5, n = 6, D = 1`$ 模 11 全 14,641 组直方图与 Laguerre–Turán 排除全部二、三次因子；$`h = 4..7`$ 精确 Haar 值、$`h = 4`$ 穷举 $`D_2 = 2`$ 计数为 0 与终端 $`(-1)^{ab}`$ 见证。
  - **Part 4（固定 $`\mathbb{F}_3[t]`$ 等次数 `1+1` 与孪生素式 `verify_f3_equal_deg_1p1.py`）**：AST 强制零浮点、零真除法检查；平方前固定公共因子引理有限 $`\mathbb{F}_3[t]`$ 精确验证（AP 模 $`LH`$ CRT 均匀性与 Selberg 分母界、$`N = 8`$ 精确归一化 36 行、176 行恒等式与 960 次 $`L`$ 恢复、18 个非零分子与 20 个 $`\Delta_{\mathrm{cross}} = 0, \widetilde{E}_1 \ne E_1 \Rightarrow \widetilde{E}_1 \mid J_2`$ 碰撞见证）；77,688 格纯整数向外取整求积（38,505 归零、34,637 格 $`2L < D`$、4,544 格 $`2L \ge D`$、2 格基本代价，$`c_B = 159/400`$ 单向 $`\le 473{,}725 \times 10^{-9}`$）；以及 $`C^2`$ 三次样条精确有理范数与全变差（$`\operatorname{Var}(w'') = 2517.37 < 6534`$，条带 $`< 1{,}375 \times 10^{-9}`$，双侧总误差 $`\le 950{,}198 \times 10^{-9} < 951/10^6 < 1/1000`$）。
- **证明与形式化边界 / Proof & formalization status**：有限核验脚本验证显式有理区间、整数不等式、有限域 DFT、多胞体覆盖与反例见证；无穷次数与所有大 $`n`$ 的渐近命题由纸面证明承担。本目录未做 Lean 4 形式化编译或公理审计。 / Finite checks certify rational brackets, integer certificates, exact finite-field DFTs, polytope grids, and counterexample witnesses; asymptotic theorems rest on the paper proofs. No Lean 4 formalization has been performed for this folder.

## 提交与贡献 / Contributions and milestones

以下记录为本稿件研究证明、敌对审稿补全、确定性双回放与预印本编译里程碑。 / The table below records the proofs, hostile-referee completions, deterministic replay, and preprint compilation milestones.

| 贡献 / Contribution | 提交者与证据 / Contributor and evidence | 时间、事件与时区 / Time, event, and timezone |
| --- | --- | --- |
| 奇特征 $`q \ge 1{,}511`$、特征二 $`q \ge 2^{12}`$ 与固定 $`q = 3`$ 掩码 Hankel 核验双回放 / Pure-stdlib verification & double replay | OurGoldbachProofs · [脚本](scripts/verify.py) · [日志](scripts/verify.log) | 2026-12-13 UTC+8 · 双回放 `cmp` 退出码 `0` |
| 英文 AMS 预印本成稿与零警告编译 / Preprint drafting & clean compilation | OurGoldbachProofs · [TeX](paper/main.tex) · [PDF](paper/main.pdf) | 2026-12-13 UTC+8 · 39 页，0 错误 / 0 警告 / 0 溢出框 |
| 中文独立纸笔推理手稿与双语总览 / Chinese notebook & bilingual README | OurGoldbachProofs · [中文手稿](MANUSCRIPT.md) · [README](README.md) | 2026-12-13 UTC+8 · 全量 GFM 数学渲染门通过 |
| 固定 $`\mathbb{F}_3[t]`$ 指数两点 Chowla（Theorem IV）与等次数 `1+1` / 孪生素式千分之一界（Theorem V，`[0.999049, 1.000951]`）就地归档与零浮点双回放 / Fixed-$`\mathbb{F}_3[t]`$ exponential Chowla (Thm. IV) & equal-degree `1+1` / Twins `[0.999049, 1.000951]` (Thm. V) in-place archive & double replay | OurGoldbachProofs · [中文手稿 §§10–12](MANUSCRIPT.md) · [脚本 V](scripts/verify_f3_equal_deg_1p1.py) · [日志 V](scripts/verify_f3_equal_deg_1p1.log) | 2026-12-15 UTC+8 · AST 零浮点双回放 `cmp` 退出码 `0` |

## 论文、引用与许可证 / Paper, citation, and license

作者 / Author **OurGoldbachProofs** · [论文 / Paper (39 pp)](paper/main.pdf) · [源码 / Source](paper/main.tex) · [Apache-2.0](../LICENSE) · [组织规范 / Publication standard](https://github.com/OurGoldbachProofs/math-repository-standard)

AI 辅助起草、敌对审稿核对及编写确定性核验脚本。引用下列手稿版本时请保留未同行评议状态以及所列文献截点与开放边界说明。 / AI assisted with drafting, hostile-referee auditing, and verification coding. Please retain the unreviewed manuscript status and stated scope boundaries when citing this version.

```bibtex
@unpublished{OurGoldbachProofs2026SmallQFqtTwinGoldbach,
  author = {{OurGoldbachProofs}},
  title  = {Uniform twin primes and binary Goldbach over small finite fields in all characteristics, and fixed-$q=3$ Hankel spectral bounds},
  year   = {2026},
  month  = dec,
  note   = {Unreviewed manuscript, anon-manuscript/17-small-q-fq-twin-primes-and-goldbach}
}
```

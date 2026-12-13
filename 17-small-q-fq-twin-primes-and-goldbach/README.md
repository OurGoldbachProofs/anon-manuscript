# 全特征小有限域多项式孪生素数与二元 Goldbach 一致界，及固定三元域掩码 Hankel 谱论 / Uniform Twin Primes and Binary Goldbach over Small Finite Fields in All Characteristics, and Fixed-$`q = 3`$ Hankel Spectral Bounds

本稿在奇特征与特征二两条战线上大幅刷新有限域多项式环 $`\mathbb{F}_q[T]`$ 孪生素数与二元 Goldbach 猜想的一致底域门槛，并在固定素域 $`q = 3`$ 上建立无条件零 Betti 奇异掩码 Hankel 四圈幂省与精确反模型审计：（1）**Theorem I（奇特征全素数幂与素域一致纪录）**：对每个固定奇素数幂 $`q \ge 1{,}511`$（含素域 $`q = 1{,}511`$ 及 $`3^7 = 2{,}187, 5^5 = 3{,}125, 7^4 = 2{,}401, 11^4 = 14{,}641, 13^3 = 2{,}197`$，实数充分门槛 $`p \ge 5`$ 为 $`1{,}508`$、$`p = 3`$ 为 $`1{,}758`$），以统一指数 $`\delta = 10^{-7}`$ 证得孪生素数与二元 Goldbach 的一致幂省渐近（较 Meng Tong `2612.01293v1` 压低 **`33.1×`**，较 Lichtman `2612.01398v1` 压低 **`15,800×`**）；并对每个奇 $`q \ge 249{,}811`$（覆盖 $`3^{12}`$）证得 $`O_q(q^{23n/24})`$（较 Meng Tong 压低 **`40,000×`**，较 Gou–Wang–Xu `2611.18825v1` 压低 $`10^{194}\times`$），同步量化纯导数纤维 Engine 2A 的 $`4p^2`$ 结构下界；（2）**Theorem II（特征二 $`q = 2^a \ge 2^{12} = 4{,}096`$ 一致纪录与全部四种 Goldbach 表述 `G1–G4`）**：将 Conn (`2612.01091v1`) 的 $`2^{19}`$ 壁垒压低 **`128×`** 至 $`2^{12}`$（$`\delta = 10^{-9}`$），统一覆盖孪生素数 `G1` 与全部四种特征二 Goldbach 表述 `G1–G4`，含自包含迹切片引理 2、不依赖引理 2 的 $`q \ge 2^{13}`$ 备份、二次纤维对数 Betti 界（引理 1）与无条件消失 Type-A 反例、$`\mathbb{F}_4`$ 两极点双投影纯重 2 证明，以及固定 $`q = 2`$ 的 $`O(n^3 2^{3n/2-m})`$ 例外界（定理 C）、`WDS` 陪集素性反例和基于 Du (`2612.01386v1`) 的双长项短互补角删去推论；（3）**Theorem III（固定 $`q = 3`$ 零 Betti 奇异掩码 Hankel 四圈幂省、精确 $`m = 5`$ 净谱与 Bruhat–Tits 障碍）**：将裸高斯权升级为奇异掩码 $`\Delta_K`$ 与变停时 $`w_{J_K}\Delta_{J_K}`$，无条件零 Betti 证得 $`Q^{-4} T_4 \le 3^{-2K/15 + o(K)}`$（$`2K - 2 \le h`$，半程给 $`T_4 \ll Q^{4 - 1/15 + o(1)}`$）与目标平均半程退相关 $`3^{-h + o(h)}`$；由 Cauchy–Binet 恒等式 $`\Delta_{d-l}\Delta_d = \chi_3\det(Y_{i+j})`$ 阐明全部偶滞后振荡；证得 $`m = 5, n = 6, D = 1`$（$`g = T^5+2T+1, (2,4)`$）的精确净谱 $`M_1 = M \in \{192, 196\}`$ 与 $`D = 1`$ 钩层不可约性（配 $`\mathrm{SL}_2`$ 反模型）；精确求出 8 态 Haar Bruhat–Tits Fredholm 行列式并在第 2 步以 $`D_2 \neq 2`$ 证伪真实 $`F'/F`$ 的独立 Haar 模型。**证据为纸面证明稿与远程 `moark` 纯标准库 Python 确定性双回放，未经独立同行评议，未作 Lean 4 形式化。**

This paper establishes sharp uniform small-$`q`$ thresholds for Twin Primes and Binary Goldbach over $`\mathbb{F}_q[T]`$ in both odd and even characteristics, together with unconditional zero-Betti Hankel spectral bounds and obstruction theory at fixed $`q = 3`$: (1) **Theorem I (All-Odd & Prime-Field World Record)**: uniform power-saving asymptotics ($`\delta = 10^{-7}`$) for both Twin Primes ($`\sigma = +1, \deg h < n`$) and Binary Goldbach ($`\sigma = -1, N \in \mathcal{M}_{n+1}`$) for every fixed odd prime power $`q \ge 1{,}511`$ (sufficient real bounds $`1{,}508`$ for $`p \ge 5`$ and $`1{,}758`$ for $`p = 3`$, covering prime fields from $`1{,}511`$ and $`3^7, 5^5, 7^4, 11^4, 13^3`$ — **`33.1×`** below Meng Tong `2612.01293v1` and **`15,800×`** below Lichtman `2612.01398v1`), plus $`O_q(q^{23n/24})`$ for every odd $`q \ge 249{,}811`$ (**`40,000×`** below Tong), alongside the derivative-fiber Pellet Engine 2A comparison; (2) **Theorem II (Characteristic-2 World Record $`q = 2^a \ge 2^{12} = 4{,}096`$ & G1–G4)**: cuts Conn's (`2612.01091v1`) $`2^{19}`$ barrier by **`128×`** uniformly for Twin Primes and all four characteristic-2 Goldbach formulations G1–G4 ($`\delta = 10^{-9}`$), including Trace-Slice Lemma 2, a Lemma-2-free backup at $`q \ge 2^{13}`$, logarithmic SNC/Segre quadratic-fiber Betti Lemma 1 with explicit Type-A counterexamples to unconditional vanishing, a two-projection pure-weight-2 proof on the $`\mathbb{F}_4`$ two-pole model, fixed-$`q = 2`$ Theorem C ($`O(n^3 2^{3n/2-m})`$ exceptional set), a WDS coset-primality counterexample, and a double-long corner deletion corollary from Du (`2612.01386v1`); and (3) **Theorem III (Fixed-$`q = 3`$ Zero-Betti Masked Hankel $`T_4`$, Exact $`m = 5`$ Spectrum, & Bruhat–Tits Obstructions)**: unconditional zero-Betti $`Q^{-4} T_4(\Delta_K), Q^{-4} T_4(w_{J_K}\Delta_{J_K}) \le 3^{-2K/15 + o(K)}`$ ($`2K - 2 \le h`$, giving $`T_4 \ll Q^{4 - 1/15 + o(1)}`$ at half-degree), target-averaged decorrelation $`3^{-h + o(h)}`$, the exact Cauchy–Binet lag-$`l`$ identity, exact $`m = 5, n = 6, D = 1`$ net spectrum $`M_1 \in \{192, 196\}`$ & $`D = 1`$ hook irreducibility (with an $`\mathrm{SL}_2`$ countermodel), and the exact 8-state Haar Bruhat–Tits Fredholm determinant paired with the Step-2 Type-A refutation ($`D_2 \neq 2`$). **The evidence consists of a paper proof manuscript and deterministic zero-dependency Python verification on `moark`. It has not undergone independent peer review or Lean 4 formalization.**

[英文论文 / PDF (39 pp)](paper/main.pdf) · [LaTeX](paper/main.tex) · [中文纸笔手稿 / Chinese notebook](MANUSCRIPT.md) · [核验脚本 / Script](scripts/verify.py) · [回放日志 / Log](scripts/verify.log)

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

| 结果 / Result | 核心陈述与边界 / Core statement and scope | 证明位置与证据 / Proof & evidence |
| --- | --- | --- |
| **Theorem I** · 奇特征一致世界纪录 | 全部固定奇素数幂 $`q \ge 1{,}511`$（含素域 $`1{,}511`$ 与 $`3^7, 5^5, 7^4, 11^4, 13^3`$）达 $`\delta = 10^{-7}`$；$`q \ge 249{,}811`$（含 $`3^{12}`$）达 $`\delta = 1/24`$，一致覆盖孪生素数与二元 Goldbach；附纯导数纤维 Engine 2A 对比与通用双次数 $`(1,1)`$ 审计 / Uniform Twin Primes & Goldbach for all odd $`q \ge 1{,}511`$ ($`\delta = 10^{-7}`$) and $`q \ge 249{,}811`$ ($`\delta = 1/24`$), plus Pellet 2A comparison | [PDF Part I](paper/main.pdf) · [手稿 / Notebook §§1–4](MANUSCRIPT.md) |
| **Theorem II** · 特征二 $`q \ge 2^{12}`$ 与 `G1–G4` | 全部 $`q = 2^a \ge 2^{12} = 4{,}096`$（$`128\times`$ 低于 Conn $`2^{19}`$）一致覆盖 `G1–G4`（$`\delta = 10^{-9}`$）；含迹切片引理 2、免引理 2 的 $`q \ge 2^{13}`$ 备份、二次纤维对数 Betti 引理 1 与反例、$`\mathbb{F}_4`$ 两极点纯重 2 证明、移动移位 Chowla（$`a \ge 9`$）、固定 $`q = 2`$ 定理 C 与 Du 双长角推论 / Uniform char-2 G1–G4 for $`q \ge 2^{12}`$, Trace-Slice Lemma 2, $`q \ge 2^{13}`$ backup, quadratic-fiber Betti Lemma 1 & counterexamples, fixed-$`q = 2`$ Thm. C & Du corner deletion | [PDF Part II](paper/main.pdf) · [手稿 / Notebook §§5–6](MANUSCRIPT.md) |
| **Theorem III** · 固定 $`q = 3`$ 掩码 Hankel 与谱障碍 | 无条件零 Betti 奇异掩码与变停时 $`Q^{-4} T_4 \le 3^{-2K/15 + o(K)}`$（$`2K - 2 \le h`$）；目标平均半程退相关 $`3^{-h + o(h)}`$；Cauchy–Binet 滞后恒等式；$`m = 5, n = 6, D = 1`$ 精确证书 $`M_1 \in \{192, 196\}`$ 与 $`D = 1`$ 钩层不可约性 + $`\mathrm{SL}_2`$ 反模型；Haar Fredholm 行列式与第 2 步 $`D_2 \neq 2`$ Type-A 证伪 / Zero-Betti masked Hankel $`T_4 \ll Q^{4-1/15+o(1)}`$, target-averaged decorrelation, Cauchy–Binet lag identity, $`m = 5`$ cert $`M_1 \in \{192, 196\}`$, & Bruhat–Tits Step-2 Type-A refutation | [PDF Part III](paper/main.pdf) · [手稿 / Notebook §§7–9](MANUSCRIPT.md) |
| **确定性核验 / Verification** | 纯标准库零浮点 $`10^{44}`$ 奇特征有理证书、968 组 Chern 循环指标、1,961 组 $`\mathbb{F}_3`$ 除子盒、特征二 3 条大整数证书与双多胞体扫描、$`\mathbb{F}_4`$ 普查与反例、$`k = 1..5`$ 全部 19,683 个精确 $`\mathbb{Z}[\zeta_3]`$ Hankel DFT、$`d = 4, 6, 8`$ 全平方自由 Cauchy–Binet、$`m = 5`$ 模 11 与 Laguerre–Turán、Haar 精确值与 $`D_2 \neq 2`$ 穷举 | [脚本 / Script](scripts/verify.py) · [日志 / Log](scripts/verify.log) · [PDF App. A](paper/main.pdf) |

**诚实边界与优先权界定 / Honest boundaries & priority scope**　（1）奇特征 $`q \le 729`$（含固定素域 $`q = 3, 5, 7`$ 等）与特征二 $`q \le 2^{11}`$ 的逐目标孪生素数 / Goldbach 渐近仍开放；Sawin Prop. 1 单凭自身已要求 $`q > 729/4 = 182.25`$。（2）固定 $`q = 3`$ 全深度 $`T_4 \ll Q^{4 - \delta}`$、临界比例 $`\theta = 101/200`$ 的最坏净谱下界、固定 $`q = 2`$ 逐目标 Goldbach 与整数逐点 `1+1` 仍为开放 Type-B 问题。（3）文献检索截止日期为 `2026-12-13`（对照 Sawin–Shusterman 2022、Sawin *Acta Math.* 2024、Gou–Wang–Xu `2611.18825v1`、Conn `2612.01091v1`、Wang–Du–Song `2612.01205v1`、Meng Tong `2612.01293v1`、Changlong Du `2612.01386v1`/`2612.01583v1` 与 Lichtman `2612.01398v1`）；特征二全域 Chowla 至 $`q = 2`$ 归功于外部预印本 Du `2612.01386v1`。 / Pointwise Twin Primes / Goldbach for odd $`q \le 729`$, char-2 $`q \le 2^{11}`$, full-depth $`q = 3`$ $`T_4 \ll Q^{4-\delta}`$, and integer `1+1` remain open Type-B problems. Literature cutoff is `2026-12-13`; char-2 Chowla down to $`q = 2`$ is credited to Du `2612.01386v1`.

## 研究背景与证明方法 / Context and proof method

- **奇特征核心引擎（Theorem I）**：先展开 $`\Lambda(G)`$ 再非对称 $`\beta`$-拆分 $`\Lambda(F)`$，将 Goldbach 次首项约束转移至单 $`\mu`$ 进程并用显式 étale 边界邻域证明（引理 4.1）；绕过通用双次数 $`(1,1)`$ Bézout 地板，用混合特征 DVR 有序根拉回算精确 sign-isotypic Chern 类 $`(1-x)^{n-3}`$ 给出高次 Betti 界（引理 3.1）；去位移互素约束后以无指标 $`\mathbb{F}_2`$ Koszul 外幂复形给出自包含消失比较（引理 5.1）；对低次采用 Hasse 导数不可分重根预算与插值/超插值双区切片（在余维 $`2t`$ 子空间 $`W_{h_0}`$ 中消去 $`2t`$ 条冗余方程得精确预期余维 $`c + e_0`$），最后借逐点 Gysin 超平面删除与 $`q > q_0`$ 斜率放大完成四个锚点认证。
- **特征二核心引擎（Theorem II）**：用双段 Sawin Lemma 8.15（$`\Lambda`$ 接无 $`2^k`$ 损耗的 $`\mu`$）加自包含迹切片引理 2（étale 边界乘积 + 对称幂特征循环推前计数）越过 Conn 的 $`y < 1/2`$ 瓶颈；双长项仅凭 Bounds 1/3/4 全覆盖例外多胞体（免 Fourier 补全与固定 $`h`$ 限制），以三条显式大整数证书认证 $`q \ge 2^{12}`$；另证二次纤维对数 SNC/Segre Betti 引理 1、两类 Type-A 反例、$`\mathbb{F}_4`$ 双投影纯重 2，以及固定 $`q = 2`$ 的定理 C 与 Du 双长角删去推论。
- **固定 $`q = 3`$ 核心引擎（Theorem III）**：借有理分式参数化 $`\Delta_k = (-1)^{\binom{k}{2}}(u/P)_2`$、乘性二次 Gauss 和配函数域 RH、三倍指标折叠引理与深单位乘法线性化，无条件零 Betti 证得奇异掩码与变停时 $`T_4 \ll Q^{4 - 1/15 + o(1)}`$；以 Cauchy–Binet 恒等式解释全部偶滞后振荡，用模 11 与 Laguerre–Turán 实根检验认证 $`m = 5`$ 净谱 $`M_1 \in \{192, 196\}`$，并以 8 态 Haar Fredholm 行列式与 $`D_2 \neq 2`$ 钉死独立 Haar 转移模型的 Type-A 失效。

## 构建与核验 / Build and verification

本目录 `scripts/verify.py` 完全使用 Python 3 标准库编写（零第三方依赖、零外部路径、零时间戳），已在远程 **`moark`** 完成独立双回放 `cmp` 逐字节一致校验（断言全开启，0 警告）。LaTeX 预印本已在远程 **`moark`**（TeX Live `latexmk` / `pdflatex`）零报错、零警告、零溢出框编译为 39 页 PDF。 / `scripts/verify.py` uses pure Python 3 standard library only (zero third-party packages, zero external paths, zero timestamps) and passed independent double-replay `cmp` verification on `moark` with assertions enabled. The LaTeX preprint compiled cleanly on `moark` to 39 pages with zero errors, zero warnings, and zero overfull boxes.

```sh
(cd paper && latexmk -pdf -interaction=nonstopmode main.tex)
set -o pipefail
python3 -B scripts/verify.py | cmp - scripts/verify.log
shasum -a 256 scripts/verify.log
```

首次生成基准日志的命令如下（复核时请运行上方 `cmp` 比对命令）： / Command used to generate the baseline log on `moark` (use the `cmp` command above to verify against it):

```sh
python3 -B scripts/verify.py > scripts/verify.log
```

`scripts/verify.log` SHA-256  
`4f18ff4f7e1cc0f2019e85f9ff2ab62834682e1df262512450135aad2d9209b3`

- **核验范围 / Verification scope**：
  - **Part 1（奇特征 Q1）**：$`10^{44}`$ 精确有理外包区间认证全部 4 个 2B 锚点（$`1{,}508 \to 1{,}511`$、$`1{,}758 \to 3^7`$、$`249{,}804 \to 249{,}811`$、$`372{,}899 \to 3^{12}`$）与 9 个奇素数 Engine 2A 临界区间；968 组引理 3.1 循环指标与 Euler Chern 类恒等式；$`\mathbb{F}_3[T]`$（$`n = 3`$）全枚举 368 组孪生 + 1,593 组 Goldbach 除子盒。
  - **Part 2（特征二 Q2）**：Theorem II 三条大整数证书、$`a = 11`$ 全局包络壁垒、$`a = 12`$（Bounds 1/3/4）与 $`a = 13`$ 备份（Bounds 1–5）网格多胞体全覆盖审计、重根必要性反例（$`l = 2, 3, 4`$）、$`\mathbb{F}_4`$ 平行对（精确和 8）、$`E_{\mathrm{quad}}(2) \approx 12.69836`$、$`\mathbb{F}_4`$ 特征多项式精确分解、$`\mathbb{F}_4`$ 小次 Goldbach 全枚举与 `WDS` 陪集素性反例。
  - **Part 3（固定 $`q = 3`$ Q3）**：$`k = 1..5`$ 全部 3、27、243、2,187、19,683 个精确 $`\mathbb{Z}[\zeta_3]`$ Hankel DFT 频率与乘性二次 Gauss 因子逐一比对；$`d = 4, 6, 8`$ 全部 54、486、4,374 个平方自由首一多项式 Cauchy–Binet 恒等式；$`m = 5, n = 6, D = 1`$ 模 11 全 14,641 组直方图与 Laguerre–Turán 排除全部二、三次因子；$`h = 4..7`$ 精确 Haar 值、$`h = 4`$ 穷举 $`D_2 = 2`$ 计数为 0 与终端 $`(-1)^{ab}`$ 见证。
- **证明与形式化边界 / Proof & formalization status**：有限核验脚本验证显式有理区间、整数不等式、有限域 DFT、多胞体覆盖与反例见证；无穷次数与所有大 $`n`$ 的渐近命题由纸面证明承担。本目录未做 Lean 4 形式化编译或公理审计。 / Finite checks certify rational brackets, integer certificates, exact finite-field DFTs, polytope grids, and counterexample witnesses; asymptotic theorems rest on the paper proofs. No Lean 4 formalization has been performed for this folder.

## 提交与贡献 / Contributions and milestones

以下记录为本稿件研究证明、敌对审稿补全、远程双回放与预印本编译里程碑。 / The table below records the proofs, hostile-referee completions, remote deterministic replay, and preprint compilation milestones.

| 贡献 / Contribution | 提交者与证据 / Contributor and evidence | 时间、事件与时区 / Time, event, and timezone |
| --- | --- | --- |
| 奇特征 $`q \ge 1{,}511`$、特征二 $`q \ge 2^{12}`$ 与固定 $`q = 3`$ 掩码 Hankel 核验双回放 / Pure-stdlib verification & double replay | OurGoldbachProofs · [脚本](scripts/verify.py) · [日志](scripts/verify.log) | 2026-12-13 UTC+8 · `moark` 双回放 `cmp` 退出码 `0` |
| 英文 AMS 预印本成稿与远程零警告编译 / Preprint drafting & remote compilation | OurGoldbachProofs · [TeX](paper/main.tex) · [PDF](paper/main.pdf) | 2026-12-13 UTC+8 · 39 页，0 错误 / 0 警告 / 0 溢出框 |
| 中文独立纸笔推理手稿与双语总览 / Chinese notebook & bilingual README | OurGoldbachProofs · [中文手稿](MANUSCRIPT.md) · [README](README.md) | 2026-12-13 UTC+8 · 全量 GFM 数学渲染门通过 |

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

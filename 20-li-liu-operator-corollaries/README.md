# Li–Liu 算子推论 / Corollaries on the Li–Liu Operator

**OurGoldbachProofs · 2026 年 12 月 / December 2026 · 未经同行评议 / Unreviewed preprint**

[英文论文 / PDF · 18 pp.](paper/main.pdf) · [LaTeX](paper/main.tex) · [中文推导 / Chinese notebook](MANUSCRIPT.md) · [有限核验 / Exact checks](scripts/verify.py) · [日志 / Log](scripts/verify.log)

对固定偶数 $`N`$，Li 与 Liu 将加权 Goldbach 误差写成 Hardy 空间的一个矩阵元。我们使用 Dirichlet GRH，先在各尺度扣除算术对角，再移动条带，得到全空间上界。只保留中央测试时，同一误差还可由迹范数更小的压缩算子精确读出。

For a fixed even target $`N`$, Li and Liu express the weighted Goldbach error as a Hardy space matrix element. Using Dirichlet GRH, we subtract the arithmetic diagonal at each scale and move the strip. Orthogonal compression to central tests preserves the observation and gives a smaller trace bound.

## 主要结果 / Main results

记 $`L=\log N`$，$`S=\mathfrak S(N)`$ 为奇异级数，$`\mathcal Q=\lVert v_{\phi,W}\rVert^2`$。下式分别给出移带后的全空间估计与中央压缩的迹范数估计。

Here $`S`$ is the Goldbach singular series. The first estimate uses the shifted strip with $`a=1/2-1/(4\log L)`$. The second concerns central compression.

```math
\mathcal Q\lVert T_{N,W}\rVert\ll_{\phi,m} S\log L,
\qquad
\lVert CT_N C\rVert_1\ll S.
```

| 位置 / Location | 结论 / Result |
| --- | --- |
| Theorem 2.1 | 谱积的保证宽度提高 $`L^4/(S^2(\log L)^2)`$ 倍。The gain compares normalized products on different strips. |
| Theorem 3.1 | 固定尺度的双模相减完全消去对角。The two odd families have an explicit mean log conductor difference, including prime power corrections. |
| Theorem 4.1 | 两个 Beta 算子均单射、自伴、迹类，正负谱均无限。The original trace norms have sharp orders $`L^2`$ and $`L`$. |
| Theorem 5.1 | 区间差异 $`d`$ 和总变差 $`V`$ 给出最优迹界。Alternating atoms attain the logarithmic loss in $`d(1+\log(V/d))`$ for $`0<d\le V`$. |
| Theorem 6.1 | 剥离 $`N^{1/3}`$ 以下及等于截点的除数。The signed tail represents the compression up to trace error $`O_\delta(N^{-1/6+\delta})`$ for each fixed $`\delta>0`$. |
| Theorem 7.1 | 精确门槛扣除高次素幂。For integer $`r>(A+2)/b`$, the truncated test $`\lambda_{\max}(Z_*)>L^{-A}`$ implies $`\gg_f NS/L^{A+2}`$ ordered prime pairs. |

**适用范围 / Scope.** 截断矩阵的逐靶正性仍待证明。两个裸零点矩阵具有相同精度的近似，二幂目标给出两者不相等的例子。恢复全部项、补显式公式修正并扣掉高次幂，才能用零作精确门槛。

Positivity of the truncated statistic at every large even target remains open. The bare zero sums can differ at powers of two. The exact zero threshold uses all terms, explicit-formula corrections and the removal of proper powers.

## 研究背景与证明方法 / Context and proof method

出发点为 Li 与 Liu 的 [A conditional proof of the Goldbach conjecture](https://hexagonmath.org/pdf/2612.01076v1) 第 6、7 节及续稿 *Equations in primes and parity violation in physics*（山东大学预印本 2233）。论文列明所用的 [Dirichlet GRH 结果及核验记录](https://math.mit.edu/~drew/erh/)。核心方法分六步推进：（1）沿 $`a \in [1/8, 1/2)`$、$`b = 1/2`$ 移动 Hardy 条带并改权 $`W(s) = N^a (1+s)^{-m}`$，在逐块取绝对值之前先扣除算术对角，再用 GRH 局部显式公式与初等 Selberg 上界筛对同一块对取小、配 Schur 检验，将全空间界压至 $`\mathcal Q\lVert T_{N,W}\rVert \ll_{\phi, m} S\log L`$；（2）借 $`u \equiv 1 + N \pmod{2N}`$ 构造免对角双导子算子 $`T_N^{\mathrm{2cond}} = T_N - T_{2N}^{[N]}`$，按 Möbius 反演给出精确导子对数均值差与 $`2^a, 2p^e`$ 有限修正；（3）在原条带与移带分别用极点秩一积分、小圆 Cauchy 导数与全支撑分布论证确立 Beta 算子 $`\mathcal K_N, K_N^\Delta`$ 的单射性、自伴迹类性与锐利 Schatten 阶；（4）由 $`H_0^1(I)`$ 等价范数与二分秩二矩形分解建立中央压缩 $`\lVert C T_N C\rVert_1 \ll S`$ 及锐利区间差异转移 $`O(d(1 + \log(V/d)))`$；（5）直接从 $`\Lambda = \mu * \log`$ 剥离 $`d \le N^{1/3}`$ 短除数，得到中心化带号尾在迹范数下的 $`O_\delta(N^{-1/6+\delta})`$ 逼近；（6）通过法向微分算子 $`\mathcal E = 1 + u\partial_u + v\partial_v`$ 消去同高零点对，建立单侧截断零点判据与 $`N = 2^k`$ 非零修正反例，并界定无方向矩、秩一扰动与合成谱的信息边界。

Starting from Sections 6–7 of Li and Liu's [A conditional proof of the Goldbach conjecture](https://hexagonmath.org/pdf/2612.01076v1) and their companion preprint *Equations in primes and parity violation in physics* (Shandong University 2233), together with [Dirichlet GRH and its verification record](https://math.mit.edu/~drew/erh/), the proofs proceed in six steps: (1) shifting the Hardy strip to $`S_{a, 1/2}`$ with $`W(s) = N^a (1+s)^{-m}`$, subtracting the arithmetic diagonal block-by-block before taking absolute values, and combining the GRH local explicit formula with an elementary Selberg upper sieve via Schur's test to obtain $`\mathcal Q\lVert T_{N,W}\rVert \ll_{\phi,m} S\log L`$; (2) forming the diagonal-free two-conductor residual $`T_N^{\mathrm{2cond}} = T_N - T_{2N}^{[N]}`$ via $`u \equiv 1+N \pmod{2N}`$ with exact mean log-conductor shifts and $`2^a, 2p^e`$ corrections; (3) establishing injectivity, trace class, and sharp spectral/Schatten orders for $`\mathcal K_N`$ and $`K_N^\Delta`$ on both strips; (4) proving $`\lVert C T_N C\rVert_1 \ll S`$ and the sharp interval-discrepancy transfer $`O(d(1+\log(V/d)))`$ via dyadic rank-2 rectangles and an alternating-atom Toeplitz inverse; (5) peeling divisors up to $`N^{1/3}`$ directly from $`\Lambda = \mu * \log`$ to isolate the centered signed tail within $`O_\delta(N^{-1/6+\delta})`$ in trace norm; and (6) cancelling equal-height zero pairs via $`\mathcal E = 1 + u\partial_u + v\partial_v`$ to obtain the one-sided truncated-zero criterion, the $`N = 2^k`$ finite-correction gap, and undirected spectral/adversarial barriers.

## 构建与核验 / Build and verification

论文给出完整解析证明；`scripts/verify.py` 完全使用 Python 3 标准库与精确整数/有理运算编写（零浮点、零第三方依赖），覆盖 103 个偶数的导子统计、179,508 个中央格、4,836 个形式对数反射、筛恒等式、差异矩阵与有限门槛测试，不计算真实 Dirichlet 零点，亦未对解析证明作 Lean 形式化。两次独立运行的日志逐字节一致。以下命令从本目录执行，生成的输出与存档比较。

The paper provides self-contained analytic proofs. The pure Python 3 standard-library script `scripts/verify.py` uses exact integer and rational arithmetic only (zero floating point, zero external packages) to verify 103 even targets for conductor statistics, 179,508 central cells, 4,836 formal logarithmic reflections, sieve identities, discrepancy matrices, and finite threshold tests. It does not compute Dirichlet zeros or formally verify the analytic proofs. Two independent runs produce byte-identical logs. Run from this directory to compare a fresh run with the archived log:

```sh
python3 -I -B scripts/verify.py | cmp - scripts/verify.log
shasum -a 256 scripts/verify.log
(cd paper && for pass in 1 2 3; do pdflatex -interaction=nonstopmode -halt-on-error main.tex || exit 1; done)
```

`scripts/verify.log` SHA-256  
`2dcd29e5c1d78a570a63c2a9e7ac47c22bfb439fa44fd56cfeb6d807b959d678`

## 提交与贡献 / Contributions and milestones

| 时间 / Time (UTC+08:00) | 作者 / Author | 事件与证据 / Event and evidence |
| --- | --- | --- |
| 2026-12-25 22:14 | OurGoldbachProofs | [确定性双回放 / Deterministic double run](scripts/verify.log) |
| 2026-12-25 22:25 | OurGoldbachProofs | [中文纸笔推导 / Chinese derivations](MANUSCRIPT.md) |
| 2026-12-25 22:26 | OurGoldbachProofs | [英文论文与编译 / Paper and build](paper/main.pdf) |

## 论文、引用与许可证 / Paper, citation, and license

作者 / Author **OurGoldbachProofs** · [论文 / Paper (18 pp.)](paper/main.pdf) · [源码 / Source](paper/main.tex) · [Apache-2.0](../LICENSE) · [组织规范 / Publication standard](https://github.com/OurGoldbachProofs/math-repository-standard)

AI 辅助整理证明、编辑和编写核验程序。 / AI assisted with proof organization, editing, and finite checks.

```bibtex
@unpublished{OurGoldbachProofs2026LiLiu,
  author = {{OurGoldbachProofs}},
  title = {Corollaries on the {Li--Liu} Operator},
  year = {2026},
  month = dec,
  note = {Unreviewed preprint, anon-manuscript/20-li-liu-operator-corollaries}
}
```

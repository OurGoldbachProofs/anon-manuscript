# 全特征小有限域多项式孪生素数与二元 Goldbach 一致界，及固定三元域 $`\mathbb{F}_3[T]`$ 谱论、指数两点 Chowla 与等次数 `1+1`

**OurGoldbachProofs · 工具 17 · 奇特征 $`q \ge 1{,}511`$ 与特征二 $`q \ge 2^{12}`$ 的 $`\mathbb{F}_q[T]`$ 孪生素数与二元 Goldbach，及固定素域 $`q = 3`$ 掩码 Hankel 谱论、指数两点 Chowla 与等次数 `1+1` / 孪生素式双侧千分之一渐近界**

> **文档性质**：独立中文纸笔推理手稿（Chinese derivation notebook）。第一至第三部分完整呈现奇特征 $`q \ge 1{,}511`$（含素域与 $`O_q(q^{23n/24})`$ 于 $`q \ge 249{,}811`$）、特征二 $`q = 2^a \ge 2^{12} = 4{,}096`$（统一覆盖孪生素数与全部四种 Goldbach 表述 `G1–G4`，含不依赖引理 2 的 $`q \ge 2^{13}`$ 备份与固定 $`q = 2`$ 例外集及双长角删去推论），以及固定素域 $`q = 3`$ 上的零 Betti 奇异掩码 Hankel 四圈界 $`T_4 \ll Q^{4 - 1/15 + o(1)}`$、目标平均半程退相关、$`m = 5, n = 6, D = 1`$ 精确净谱证书 $`M_1 \in \{192, 196\}`$ 与 Bruhat–Tits 树 Type-A 障碍（对应英文预印本 [`paper/main.tex`](paper/main.tex) / [`paper/main.pdf`](paper/main.pdf) 与确定性核验 [`scripts/verify.py`](scripts/verify.py) / [`scripts/verify.log`](scripts/verify.log)）。**第四部分（2026-12-15 就地增补，暂不另起新论文）**进一步攻克固定三元域 $`\mathbb{F}_3[T]`$，建立：（1）**定理 IV**：任意加性特征扭转下的指数两点 Möbius / Liouville Chowla 与宏观双除数界 $`18(d+e) \le (1-\eta)n`$（含独立仓 `OurGoldbachProofs/fq-char3-exp-two-point-chowla`）；（2）**定理 V**：固定 $`\mathbb{F}_3[t]`$ 等次数二元强哥德巴赫（$`X + Y = F`$）与非零移位素式对 / 孪生素式（$`Y - X = F`$，含精确孪生 $`F = 1`$）的一致双侧千分之一渐近窗口 **`[0.999049, 1.000951]`**（相对误差 $`\le 951/10^6 < 10^{-3}`$），经零浮点纯标准库脚本 [`scripts/verify_f3_equal_deg_1p1.py`](scripts/verify_f3_equal_deg_1p1.py) / [`scripts/verify_f3_equal_deg_1p1.log`](scripts/verify_f3_equal_deg_1p1.log) 独立双回放认证。

---

## 0　核心结论、精确量词与红队排错总览

设 $`q = p^a`$ 为固定素数幂，$`\mathcal{M}_n \subset \mathbb{F}_q[T]`$ 为首一 $`n`$ 次多项式集合，所有除数与模数取首一，范数 $`\lvert P \rvert = q^{\deg P}`$。von Mangoldt 函数 $`\Lambda(P^v) = \deg P`$（$`P`$ 不可约，$`v \ge 1`$），其余取零。对非零目标 $`D \in \mathbb{F}_q[T]`$，二元奇异级数为

```math
\mathfrak{S}_q(D) = \prod_{P \mid D} \bigl(1 - \lvert P \rvert^{-1}\bigr)^{-1}
\prod_{P \nmid D} \bigl(1 - (\lvert P \rvert - 1)^{-2}\bigr).
\tag{0.1}
```

当 $`q = 2`$ 且多项式次数 $`\ge 2`$ 时，奇异级数非零当且仅当 $`T(T+1) \mid D`$；对所有 $`q \ge 3`$，恒有 $`\mathfrak{S}_q(D) \ge \mathfrak{S}_q(1) > 0`$。

### 0.1　五大主定理

**定理 I（奇特征全素数幂与素域一致世界纪录）**　对每个固定奇素数幂 $`q \ge 1{,}511`$（实数充分门槛：$`p \ge 5`$ 时 $`q \ge 1{,}508`$，$`p = 3`$ 时 $`q \ge 1{,}758`$；由于 $`3^6 = 729 < 1{,}508 < 1{,}758 < 2{,}187 = 3^7`$，$`q \ge 1{,}511`$ 统一覆盖全部奇素数幂，首个域即素域 $`q = 1{,}511`$），一致于：
- **孪生素数 / 素数对**：$`\sigma = +1`$，任意非零 $`D = h`$ 满足 $`\deg h < n`$，$`G = h + F \in \mathcal{M}_n`$；
- **二元 Goldbach**：$`\sigma = -1`$，任意首一 $`D = N \in \mathcal{M}_{n+1}`$，$`G = N - F \in \mathcal{M}_{n+1}`$；

均有

```math
\sum_{F \in \mathcal{M}_n} \Lambda(F)\Lambda(D + \sigma F)
= q^n \mathfrak{S}_q(D) + O_q\!\left(q^{(1-\delta)n}\right),
\tag{0.2}
```

其中对一切奇 $`q \ge 1{,}511`$ 可取统一指数 $`\delta = 10^{-7}`$；对一切奇 $`q \ge 249{,}811`$（$`p \ge 5`$ 时 $`q \ge 249{,}804`$，$`p = 3`$ 时 $`q \ge 372{,}899`$，覆盖 $`3^{12} = 531{,}441`$）可取 $`\delta = 1/24`$，即误差 $`O_q(q^{23n/24})`$。较此前最佳记录（Meng Tong `2612.01293v1` 的 $`50{,}000`$ 与 $`10^{10}`$；Lichtman `2612.01398v1` 的 $`(600ep)^2`$；Gou–Wang–Xu `2611.18825v1` 的 $`10^{200}`$；Sawin–Shusterman *Ann. of Math.* 2022 的 $`685{,}090 p^2`$），全奇数域门槛压低 **`33.1×`**（相对 Lichtman 压低 **`15,800×`**），$`q^{23n/24}`$ 门槛压低 **`40,000×`**，并同步将每个小奇素数首覆域压低 1–3 个幂次：$`3^7 = 2{,}187`$、$`5^5 = 3{,}125`$、$`7^4 = 2{,}401`$、$`11^4 = 14{,}641`$、$`13^3 = 2{,}197`$。

**定理 II（特征二一致世界纪录 $`q \ge 2^{12} = 4{,}096`$、全部四种 Goldbach 表述 `G1–G4` 与固定 $`q = 2`$ 边界）**　设 $`q = 2^a \ge 2^{12} = 4{,}096`$（较 Conn `2612.01091v1` 的 $`2^{19}`$ 压低 **`128×`**），$`n_1 = n`$，$`n_2 = N \in \{n, n-1\}`$，$`\alpha, \beta \in \mathbb{F}_q^\times`$，非零 $`H`$ 满足同次时 $`\deg(H - \alpha T^n - \beta T^n) < n`$ 或相邻次 $`N = n - 1`$ 时仅需 $`[T^n]H = \alpha, \deg H = n`$（允许次首项 $`[T^{n-1}]H`$ 任意）。则一致有

```math
\sum_{\substack{F \in \mathcal{M}_n,\, G \in \mathcal{M}_N \\ \alpha F + \beta G = H}} \Lambda(F)\Lambda(G)
= q^N \mathfrak{S}_q(H) + O_q\!\left(q^{(1-\delta)N}\right), \qquad \delta = 10^{-9},
\tag{0.3}
```

统一覆盖 `G1`（孪生素数 $`P_2 = P_1 + h`$）、`G2`（固定首系数 $`c \notin \{0,1\}`$）、`G3`（首系数对求和）与 `G4`（相邻次数 $`m = n-1`$）。此外：
1. **迹切片引理 2** 在任意特征下给出固定次首系数 $`[T^{l-1}]F = w`$ 的 Möbius 进程精确上界；**§9.1** 另给不依赖引理 2 的 $`q \ge 2^{13}`$ 独立备份，适用 $`N < n \le (1 + 10^{-8})N`$。
2. **二次纤维对数 Betti 界（引理 1）**：对一般 $`K`$ 个极面与三次分子、二次整相位给出精确 $`B_{\mathrm{quad}}(d, K)`$ 与指数底 $`E_{\mathrm{quad}}(\rho)`$（$`E_{\mathrm{quad}}(2) \approx 12.69836`$），并给出无附加条件二次纤维高次消失的两类 Type-A 反例（$`\mathbb{F}_3`$ 系数下 $`H_c^{3D} \neq 0`$；平行对 $`Y^3(1/X + 1/(X+1))`$ 下 $`H_c^{4D-2} \neq 0`$）及 $`\mathbb{F}_4`$ 两极点模型的双投影纯重 2 与 $`h_c^2 = 5`$ 精确证明。
3. **固定 $`q = 2`$ 定理 C 与双长角推论**：对 $`T(T+1) \mid H`$，同次 `G1` 与异次 `G4`（$`n/2 < m \le n`$）无表示目标数均至多 $`O(n^3 2^{3n/2 - m})`$（$`m = n, n-1`$ 给 $`O(n^3 2^{n/2})`$）；给出前缀受限稀疏族与 `WDS` 陪集素性反例，并由 Changlong Du (`2612.01386v1`, Cor. 5.3) 推出删去双长项短互补角 $`i + j \le \eta n / 2`$ 的推论。

**定理 III（固定素域 $`q = 3`$ 零 Betti 掩码 Hankel 四圈幂省、目标平均退相关、$`m=5`$ 精确净谱与 Bruhat–Tits 障碍）**　设 $`q = 3`$，$`d = 2h`$，$`Q = 3^h`$，$`H = 2T^d + H_0`$，$`F = H - mn`$（$`m, n \in \mathcal{M}_h`$），$`F'/F = \sum_{i \ge 0} S_i T^{-i-1}`$，$`B_k = (S_{i+j})_{0 \le i,j < k}`$，奇异掩码 $`\Delta_k = \chi_3(\det B_k)`$（$`\chi_3(0) = 0`$），最后正规下标 $`J_K = \max\{0 \le k \le K : \Delta_k \neq 0\}`$。则：
1. **无条件零 Betti 四圈幂省**：对一切 $`2K - 2 \le h`$ 及任意预设权 $`\lvert w_j \rvert \le 1`$，有

```math
Q^{-4} T_4(\Delta_K) \le 3^{-2K/15 + o(K)}, \qquad
Q^{-4} T_4(w_{J_K} \Delta_{J_K}) \le 3^{-2K/15 + o(K)}.
\tag{0.4}
```

取 $`K = \lfloor (h+1)/2 \rfloor`$ 即得 $`T_4 \ll Q^{4 - 1/15 + o(1)}`$，彻底消除裸高斯权 $`Z_k`$ 在奇异格上的爆炸（$`h = 6, k = 12`$ 时曾炸至 $`50.57 Q^4`$）。
2. **目标平均半程退相关**：对任意仅依赖前 $`h`$ 个自由系数的有界权 $`\lvert w \rvert \le 1`$，有 $`\mathbb{E}_{H_0} \lvert \mathbb{E}_{m,n} \mu(H - mn) w(H - mn) \rvert^2 \le 3^{-h + o(h)}`$。
3. **滞后 $`l`$ 相关的精确 Cauchy–Binet 恒等式**：对任意偶次平方自由 $`F`$ 均有 $`\Delta_{d-l} \Delta_d = \chi_3 \det(Y_{i+j})_{i,j<l}`$（$`Y_i = \sum_{F(x)=0} x^i / F'(x)^2`$），在均匀 $`Y`$ 模型下有符号期望恰为 $`(-1)^{l/2}(2/3)3^{-l/2}`$（偶 $`l`$），解释了 $`h = 6..10`$ 数值表中的交替振荡 $`-0.245, +0.080, -0.030`$。
4. **精确净谱证书与反模型**：对 $`m = 5, n = 6, D = 1`$ 的 $`g = T^5 + 2T + 1`$ 与 $`(a, b) = (2, 4)`$，经 $`s = 1..18`$ 钩计数、模 11 筛与 Laguerre–Turán 实根判据精确证得 $`M_1 = M \in \{192, 196\}`$（占原始 GOS 秩 $`196`$ 的 $`\ge 98\%`$）；证明 $`m \ge 8`$ 时 $`D = 1`$ 钩层 $`H_j`$ 几何不可约且两两不同构，同时给出 $`\mathrm{SL}_2`$ 反模型 $`\mathrm{Sym}^N \oplus (-\mathrm{Sym}^{N-2})`$ 否定“不可约 + 正交 $`\implies`$ 大净谱”，并指出最坏对 $`g = T(T-1), n = 5, (4,8)`$ 存在权 3 公因子 $`1 + 3z + 27z^2`$。
5. **Bruhat–Tits 树 Haar 转移精确解与第二步 Type-A 证伪**：求出 8 态 Haar 有符号欧氏转移矩阵的精确 Fredholm 行列式（主衰率 $`\rho_1 = (1+\sqrt{2})/3 = 3^{-0.197739\ldots}`$），同时证明对真实 $`F'/F`$（$`3 \nmid d`$）第二步跳长 $`D_2 = 2`$ **代数上不可能**（因为第一步预测分式 $`S_0/(T-c)`$ 自动满足 $`S_{3i} = S_i`$），并证明双轨同步锁定 $`s_i + s_{i-1} \le h - r`$、完整商柱在 $`s > h/4`$ 处的熵坍缩 $`3^{h-4s}`$，修正原碰撞代码的终端互反号 $`(-1)^{ab}`$ 并隔离出剩余 Type-B 非对角碰撞接口 `(11)`。

**定理 IV（固定三元域 $`\mathbb{F}_3[T]`$ 指数两点 Möbius / Liouville Chowla 与宏观双除数界 $`18(d+e) \le (1-\eta)n`$）**　在固定素域 $`q = 3`$ 上，对任意 $`\eta \in (0, 1)`$ 存在常数 $`C, c > 0`$，一致于一切 $`n \ge 1`$、$`\lambda \in \{\pm 1\}`$、非零 $`h \in \mathbb{F}_3[T]`$（满足 $`\lambda \mathcal{M}_n + h = \mathcal{M}_n`$）与任意酉加性特征 $`\psi : \mathbb{F}_3[T] \to S^1`$：
1. 对一切满足 $`18(d+e) \le (1-\eta)n`$ 的除数次数 $`(d, e)`$，后求和双除数和有指数消去 $`O_\eta(3^{-cn})`$；取 $`d = e = 0`$ 立即推出逐点互素指数两点 Möbius 与 Liouville Chowla 消去；
2. 对固定互素等差级数 $`19(d+e) + 6\min(d,e) \le (1-\eta)n`$、单行四分支与 $`[0, 1/6 - \sigma]^2`$ 四项 Selberg 筛得 $`O((\log n / n)^4)`$，并给出小斜率任意非比例线性型 $`(aX+b, cX+d)`$ 的指数消去与保留因子矩阵 $`2 \to 2`$ 算子范数幂省（详见伴随公开仓库 `OurGoldbachProofs/fq-char3-exp-two-point-chowla`）。

**定理 V（固定三元域 $`\mathbb{F}_3[t]`$ 等次数二元强哥德巴赫 `1+1` 与孪生素式双侧千分之一渐近界）**　在 $`\mathbb{F}_3[t]`$ 中，记 $`\mathcal{P}_N`$ 为首一 $`N`$ 次不可约多项式集合，对 $`\lambda \in \{\pm 1\}`$ 与 $`F \in \mathcal{F}_{N,\lambda} := \{F \in \mathbb{F}_3[t] \setminus \{0\} : \deg F \le N,\; [t^N]F = 1 + \lambda\}`$，令 $`G_\lambda(F) := \#\{(X, Y) \in \mathcal{P}_N^2 : X + \lambda Y = F\}`$。基于 Sihan Chen (`hexagon:2612.01695v1`, 2026-12) 的临界多项式与特征 3 宽带框架，经四处高风险铰链独立换席复核、等次数化补丁、**平方前固定公共因子引理（$`v + 2u - \ell \le (1-\delta)N`$）**、广义奇长度删除、共享并集平方筛 $`W_H`$、分段自适应双中心恒等式（$`c_B = 159/400 = 0.397500`$）与消除半次 $`1/\varepsilon`$ 奇点的附录 A 光滑 $`C^2`$ 三次样条截断，一致证得：

```math
\limsup_{N\to\infty}\ \sup_{\substack{\lambda = \pm 1 \\ F \in \mathcal{F}_{N,\lambda}}}
\left|\frac{N^2 G_\lambda(F)}{3^N \mathfrak{S}_3(F)} - 1\right|
\;\le\; \frac{951}{10^6} \;<\; \frac{1}{1000},
\tag{0.5}
```

即对全部充分大 $`N`$ 与全部允许目标 $`F \in \mathcal{F}_{N,\lambda}`$（含和式强哥德巴赫 $`X + Y = F`$ 与差式素数对 $`Y - X = F`$，特别包含精确孪生素式 $`F = 1`$），归一化素式对计数一致落于双侧区间 **`[0.999049, 1.000951]`**（精确向外取整认证误差 $`\le 950{,}198 \times 10^{-9}`$）。同时证明了三项尖锐紧性边界：原稿 §12/§16/§18 均不会在特征 3 下自动清空残余微型四边形 $`Q`$（面积 $`71/40480 \approx 0.001754`$），且特征 3 起点大平方剔除是 $`(L_\alpha / L_\beta)' = 0 \implies B_\alpha = B_\beta`$ 的严格必要支持边界。

### 0.2　红队审计截获的七项隐蔽错觉与修复

1. **Goldbach 先展开顺序陷阱（已修）**：先展开 $`\Lambda(F)`$ 会把 Goldbach 次首项约束 $`[T^n]G = [T^n]N - 1`$ 冻进短除数 $`\Lambda`$ 进程；改为**先展开 $`\Lambda(G)`$**，该约束只落入单 $`\mu`$ 进程 $`S_1`$，由引理 4.1 经显式 étale 边界邻域闭合。
2. **通用双次数 $`(1,1)`$ Bézout 地板（已绕过）**：纯 Bézout 图被锁在 $`(4e\rho)^d`$（$`q \ge 16{,}500`$）；引理 3.1 直接拉回有序根覆盖并在混合特征 DVR 上算 Chern 类，配合 §4 双区重根切片把全奇特征门槛压至 $`1{,}511`$。
3. **超出插值区 $`e_0 > 0`$ 方程计数冗余（敌对审稿补全）**：原始统计写 $`(r-l)+(2A+t)`$ 看似比 $`c+e_0`$ 多出 $`2t`$ 个方程；实际 $`V_{\mathrm{sub}}`$ 与 $`\{((h_0 h_1)^2 g_1, (h_0 h_2)^2 g_2)\}`$ 均落在 $`(r-2t)`$ 维子空间 $`W_{h_0} = \{h_0^2 \mid a_1 f_2 - a_2 f_1 + \sigma D_*\}`$ 内，剔除 $`2t`$ 条冗余方程后预期余维恰好为 $`(r-l-2t)+(2A+t) = c + e_0`$。
4. **特征二重根冻结不足与反例**：在 $`Q_T = T^l(T^{2l}+T+1)`$ 上即便冻结至 $`2l-1`$ 阶仍会翻转坏根留数，证明通用二次纤维冻结须取 $`J_T^2 \mid \Delta s`$（四次参数为 $`J_U \mid \Delta w`$）。
5. **特征二 `Lichtman` 二次 Bézout 退化与 `WDS` 陪集反例**：二次 Bézout 在 $`D = l/2`$ 处二进制成本高达 $`5.4483`$（需 $`q \ge 2^{21}`$–$`2^{23}`$，反而劣于 Conn 的 $`2^{19}`$）；且在 `WDS` 陪集上 $`F_0 \mapsto F_0 + F_1`$ 保持 $`(F_1, F_0 \bmod F_1)`$ 与平方自由性却引入素因子 $`T`$，证明陪集权不可直接编码素性。
6. **固定 $`q = 3`$ 末滞后非零与“$`-1/4`$ 非精确恒等式”**：Cauchy–Binet 恒等式证明每个偶滞后 $`l = 2, 4, 6`$ 均有非零交替信号，彻底否决“$`k \le d-3`$ 相关趋零”。
7. **终端互反号漏洞与 Haar 独立性坍缩**：修复碰撞代码缺失的终端 $`(-1)^{ab}`$（见证 $`h=4, m=T^4, n=T^4+T^3+2T^2`$），并以 $`D_2 \neq 2`$ 在第 2 步直接证伪真实 $`F'/F`$ 的独立 Haar 转移模型。

---

## 第一部分：奇特征 $`q \ge 1{,}511`$ 与 $`q \ge 249{,}811`$（定理 I）

### 1　非对称 $`\beta`$-拆分与先展开 $`\Lambda(G)`$

记 $`b = m - n \in \{0, 1\}`$（素数对 $`b = 0`$，Goldbach $`b = 1`$）。选定 $`1/2 < \beta < \theta < 1`$，令 $`J = \lfloor \theta n \rfloor`$，$`K = \lfloor \beta n \rfloor`$，$`\lambda = \theta + \beta - 1 > 0`$。对任意次数 $`O(n)`$ 的辅助多项式 $`H`$，因子计数满足 $`2^{\omega(H)} = q^{o(n)}`$，且素因子全来自 $`H`$、次数 $`O(n)`$ 的首一多项式个数亦为 $`q^{o(n)}`$。

先施加 $`(F, D) = 1`$（删去的非零项仅为 $`P \mid D`$ 的次幂，总权 $`O(n^3)`$），随后**先展开 $`\Lambda(G) = -\sum_{C \mid G} \mu(C)\deg C`$**：

1. **短除数段（$`j = \deg C \le J`$）**：固定平方自由且与 $`D`$ 互素的 $`C`$，条件化为单一同余 $`F \equiv -\sigma D \pmod C`$（单位类）。调用 **Sawin (*Acta Math.* 233, 2024, Lemma 8.15)** 的精确二项式和，恢复 $`(F, D) > 1`$ 每模仅损 $`O(n)`$，得误差相对 $`q^n`$ 的指数节约率为 $`(1 - x)s - P(x)`$（$`x = j/n, s = \frac{1}{2}\log q`$），其中

```math
\mathcal{H}(A, B) = A\log A - B\log B - (A-B)\log(A-B), \qquad
P(x) = x\log 2 + \mathcal{H}(1+x, 1-x).
\tag{1.1}
```

主项除以 $`q^n`$ 为 $`-\sum_{j \le J} j [z^j] \prod_{P \nmid D}(1 - z^{\deg P}/(\lvert P \rvert - 1))`$，提出 $`1 - z = \prod_P(1 - z^{\deg P}/\lvert P \rvert)`$ 后在 $`\lvert z \rvert \le \sqrt{q}`$ 上解析且为 $`q^{o(n)}`$，截断误差 $`q^{-J/2 + o(n)}`$，负导数恰为 $`\mathfrak{S}_q(D)`$。

2. **长除数段（$`j > J`$）**：令 $`G = BC`$，对 $`\Lambda(F)`$ 作非对称拆分

```math
\Lambda(F) = -\sum_{\substack{Q \mid F \\ \deg Q \le K}} \mu(Q)\deg Q
             -\sum_{\substack{Q \mid F \\ \deg Q < n - K}} \mu(F/Q)(n - \deg Q).
\tag{1.2}
```

令 $`F = QZ, k = \deg Q`$，固定互素对 $`(B, Q) = 1, (BQ, D) = 1`$，取 $`Bu \equiv D \pmod Q`$（$`\deg u < k`$），则全部解由长度 $`L = j - k - b`$ 的自由变量 $`w \in \mathbb{F}_q[T]_{<L}`$ 唯一参数化：

```math
C = u + Q(V_0 + w), \qquad Z = \sigma(Bu - D)/Q + \sigma B(V_0 + w),
\tag{1.3}
```

素数对取 $`V_0 = T^{j-k}`$；Goldbach 取首一 $`V_0`$ 使其次首项等于 $`[T^n]N - 1 - [T^{\deg B - 1}]B - [T^{k-1}]Q`$，迫使 $`Z`$ 自动首一。第一段 $`S_1`$ 仅含单 $`\mu(C)`$（$`Q`$ 平方自由）；第二段 $`S_2`$ 含双 $`\mu(C)\mu(Z)`$，此时 $`L \ge \lambda n - O(1)`$，两式次数和 $`r = j + n - k = n + L + b`$，行列式 $`a_1 b_2 - a_2 b_1 = -\sigma D`$。这一非对称拆分将自由维数从对称 $`n/2`$ 提升至近两倍宽的 $`L \ge (\theta + \beta - 1)n`$。

### 2　混合特征有序根拉回 Chern 类 Betti 界（引理 3.1）

**引理 3.1**　在 $`\mathbb{A}^l`$ 上有 $`h \in \{1, 2\}`$ 个系数仿射线性的二元齐次型，次数 $`n_\nu \ge \max(3, l)`$，总和 $`r = \sum n_\nu`$。设 $`U`$ 为各自判别式非零的开集，$`\mathcal{L}`$ 为判别式乘积平方根对应的 $`\mathbb{Q}_2`$ 符号层（$`p \neq 2`$）。则对全部 $`0 \le i \le l`$ 均有

```math
b^i(U, \mathcal{L}) \le [z^i](1 + 2z)^{r - 3h}(1 + z)^{4h - 1} \le 2^i \binom{r + h - 1}{i}.
\tag{2.1}
```

**推导核心**：
1. 借一般仿射弱 Lefschetz、Artin 仿射消失与 **Wan–Zhang (`2501.12623`, Lemma 3.1)** 的等特征中次特化，只需计算一般 $`d = i`$ 维截面 $`\ell_\nu : \mathbb{P}^d \hookrightarrow \mathbb{P}^{n_\nu}`$ 上带符号层的紧支撑 Euler 数 $`(-1)^d \chi_c`$。
2. **全特征横截光滑性**：将有序根覆盖 $`(\mathbb{P}^1)^{n_\nu} \to \mathbb{P}^{n_\nu}`$ 沿所有 $`\ell_\nu`$ 同时拉回。按每组互异根数 $`c_\nu`$ 分层（总维数 $`c = \sum c_\nu`$），用简单分式展开可知有序根映射在整个光滑源上的微分秩恒为 $`c`$（**无需对重数作除法，故在所有特征下均成立**）。Jacobian 维数计数证明纤维积及其在无穷超平面上的限制对一般映射均光滑，且相对混合特征离散赋值环保持相对光滑。
3. **免野分歧的混合特征提升**：由光滑适当基变换，可将有序根群作用的符号 Euler 数无损提升至特征零，避免在 $`p \mid n_\nu!`$ 时直接对野分歧置换套用 Lefschetz 不动点公式。
4. **特征零循环指标 Chern 类计算**：对循环型 $`(m_1, \ldots, m_c)`$ 的不动点映射 $`g : (\mathbb{P}^1)^c \to \mathbb{P}^n`$，推前 Chern 类 $`g_* c(T(\mathbb{P}^1)^c)`$ 的 $`x^{n-j}`$ 系数为 $`2^{c-j} j! e_j(m_1, \ldots, m_c)`$；按符号平均后得生成函数

```math
[u^n]\, j!\, [v^j] \exp\!\left(\sum_{m \ge 1} \frac{(-1)^{m-1} u^m}{m}(2 + mv)\right)
= [u^{n-j}](1 + u)^{2-j},
\tag{2.2}
```

故对 $`n \ge 3`$ 平均推前类恰为 $`(1 - x)^{n-3}`$。再除以法丛类 $`(1 + x)^{n_\nu + 1}`$ 并减去无穷截面，经形式留数代换 $`x = z/(1+z)`$ 即得

```math
(-1)^d [x^d] (1 + x)^{d - r - h} (1 - x)^{r - 3h}
= [z^d] (1 + 2z)^{r - 3h} (1 + z)^{4h - 1}.
\tag{2.3}
```

### 3　带次高项的 Möbius 进程（引理 4.1）与去互素消失（引理 5.1）

**引理 4.1（单 $`\mu`$ 进程 $`S_1`$）**　对平方自由 $`Q`$（$`k = \deg Q \ge 2`$）、单位类 $`a`$ 及可选固定次首项 $`[T^{j-1}]C = -\tau`$（$`b \in \{0, 1\}`$，$`d = j - k - b \ge 0`$），有 $`\lvert \sum \mu(C) \rvert \ll_q (j+1)^{O(1)} q^{d/2} 2^d \binom{j}{d}`$。
- **证明要点**：在 $`(\mathbb{P}^1)^j \times \mathbb{A}^1_\tau`$ 上齐次化乘积方程 $`\prod_i (\alpha - x_i) = a(\alpha)`$（$`Q(\alpha) = 0`$）与和方程 $`\sum_i x_i = \tau`$。在边界各精确分层（无穷根集 $`I`$ 必含至少两个根，每 $`\alpha`$ 对应非空 $`I_\alpha`$），选取 $`i_0 \in I`$ 与各 $`i_\alpha \in I_\alpha`$，令 $`v'_{i_0} = v_{i_0}/(1 + H v_{i_0})`$ 并联立

```math
y'_\alpha = y_\alpha \frac{e_\alpha(v', x'_{\mathrm{fin}})}{e_\alpha(v, x_{\mathrm{fin}})(1 + H v_{i_0})}, \qquad
H = -\tau + \sum_\alpha (y'_\alpha - y_\alpha).
\tag{3.1}
```

层上唯一指定解 $`y' = 0, H = -\tau`$ 的 Jacobian 可逆，从而给出相对底的公共 étale 邻域，证明边界复形 $`K = R(\bar{f}z)_* z^* Ru_* \mathbb{Q}_2`$ 的全部上同调层为几何常数层的逐次扩张。结合仿射维数界与无附加条件时 **Sawin Lemma 4.6** 的上界 $`d+2`$，紧支撑 Leray 谱序列迫使固定 $`\tau`$ 后符号 $`H_c^i = 0`$（$`i > d+1`$）；余下 $`d, d-1`$ 两次直接由引理 3.1 界出。再用精确卷积 $`\mu(C)\mathbf{1}_{(C,D)=1} = \sum_{\mathrm{rad}(E) \mid D,\, E \mid C} \mu(C/E)`$ 消去互素约束，给出 $`S_1`$ 的节约率 $`(\theta - \beta)s - M(\theta, \beta) - o(1)`$，其中 $`M(x, y) = (x-y)\log 2 + \mathcal{H}(x, x-y)`$。

**引理 5.1（去位移互素限制后的消失）**　在 $`f_i = a_i w + b_i`$（$`(a_i, b_i) = (a_1, a_2) = 1, D_* = a_1 b_2 - a_2 b_1 \neq 0`$）上，即使允许 $`f_1, f_2`$ 共享 $`D_*`$ 的根，仍有

```math
H^i(U, \mathcal{L}) = 0 \qquad \bigl(i < \kappa(l) := \max(0, \lfloor l/2 \rfloor - 5)\bigr).
\tag{3.2}
```

**要点**：在 $`W = \{\mathrm{Res}(f_1, g_1)\mathrm{Res}(f_2, g_2) \neq 0\} \subset \mathbb{A}^l \times k[T]_{<r}`$（$`g_i = f_i' + a_i v`$）中，对任意固定 $`w`$，在 $`G = (f_1, f_2)`$ 上的正确相容条件为 $`(g_1 - f_1')/a_1 \equiv (g_2 - f_2')/a_2 \pmod G`$（并非 $`g_1 \equiv g_2`$）。任何在 $`D_*`$ 之外具奇重根的 $`f_1`$ 均含孤立穿孔二次层从而全纤维紧支撑上同调为零，故存活支撑 $`f_1 = c G_1 H^2`$（$`G_1 \mid D_*`$）的维数至多 $`\lfloor l/2 \rfloor`$。配合无指标有限标记外幂复形 $`\bigwedge^\bullet \mathcal{P}`$（特征 2 下无须除以 $`j!`$）与 $`2^m`$ 模长正合列逆极限，给出 **GWX Prop. 7.1** 比较定理的自包含证明并得 `(3.2)`。

### 4　双区重根切片、冗余方程修复、Gysin 互素消去与精确证书

为免在 $`\kappa(l) \le i < \lfloor f l \rfloor`$ 过早支付全判别式 `(2.1)` 的指数费用，用带指标标记外幂复形 $`\bigwedge^j \mathcal{P}`$（系数 $`\mathbb{F}_2`$）与 Hasse 导数不可分重根维数预算：当 $`j \le (1 - 1/p)l`$ 时 $`\dim I_j \le l - j`$（此即 $`p = 3`$ 取 $`f = 2/3`$ 而 $`p \ge 5`$ 取 $`f = 389/500 < 4/5`$ 的精确几何来源！），故 $`b^i(U, \mathcal{L}) \le \sum_{j=1}^i b_c^{2l-i-j}(I_j, \mathbb{F}_2)`$。按公共标记 $`h_0`$（次 $`t`$）与单标 $`h_1, h_2`$（次 $`a, b'`$，$`a + b' = A = j - 2t`$）分两区：

1. **插值区 $`2(j - t) \le l`$（I 行）**：CRT 给出配置底上的仿射丛，对互素方程 $`P h + Q h' h_0 = 1`$ 用 $`\mathbb{P}^D \times \mathbb{P}^{2A+t}`$ 双次数 $`(2, 1)`$ 完交中次特化及 $`u = 1/32`$（$`H = 33, W = 9/7`$），得 $`\mathrm{poly} \cdot H^d W^{2A+t} (1 + 1/H)^{N_0 - l}`$。
2. **超出插值区 $`e_0 = 2(j - t) - l > 0`$（N0/N1/N2 行）**：向 $`(h_1, h_2)`$ 空间投影准有限！作 $`m_0 = l - i`$ 次一般 Segre $`\mathbb{P}^a \times \mathbb{P}^{b'}`$ 超平面切片，并引入首一商 $`g_\nu = f_\nu / (h_0 h_\nu)^2`$（共 $`r - 2j`$ 自由系数）。
   - **关键方程计数（敌对审稿补全）**：因为 $`h_0^2 \mid D_*`$ 且 $`(a_1, h_0) = 1`$，原 $`l`$ 维子空间 $`V_{\mathrm{sub}} = \{(a_1 w + b_1, a_2 w + b_2)\}`$ 与分解轨迹 $`\{((h_0 h_1)^2 g_1, (h_0 h_2)^2 g_2)\}`$ **同时落在余维 $`2t`$ 的子空间 $`W_{h_0} = \{h_0^2 \mid a_1 f_2 - a_2 f_1 + \sigma D_*\}`$ 内**！因此在 $`W_{h_0}`$ 内只需施加 $`r - l - 2t`$ 条线性方程，加上 $`2A + t`$ 条 Bézout 方程，辅助变量数 $`c = r - 3t`$，有效方程数恰为 $`(r - l - 2t) + (2A + t) = c + e_0`$，在三块中多次数至多 $`(2, 2, 1)`$。取 $`T = 79/100000, V = 91/5000`$ 经中次特化即得线性包络 $`\mathcal{T}(l) \le \mathrm{poly} \sum_{\mathrm{rows}} \exp(C N_0 - B l)`$。
3. **精确 Gysin 互素消去与大域斜率**：对 $`\mathbf{1}_{(C, D) = 1} = \sum_{E \mid (C, D)} \mu(E)`$，每个 $`e = \deg E < L`$ 在 $`e`$ 个几何位置排除两式之根，逐点 Gysin 归纳给出至多额外因子 $`(1 - 2 x_0 e^B)^{-e}`$；证书断言 $`s_0 - B > \log 3`$，使 $`2 x_0 e^B + q_0^{-1} e^B < 1`$，从而 $`q^{-e}`$ 完全吸收删点费用。当 $`q > q_0`$ 时，保留实际 $`q^{-e - i/2}`$ 并利用 $`e + i/2 \ge L/4 - O(1)`$，得额外增益 $`(\lambda n / 4)\log(q/q_0)`$，严格压过目标指数，故只需在四个整数锚点认证严格不等式！
4. **纯导数纤维 Engine 2A 对比**：写 $`w = r_0 + v^p`$（$`t = \lceil l/p \rceil`$），由 Pellet 恒等式化为至多 $`M_0 \le 2n`$ 个穿孔上的二次字符乘积，保留精确二项式和得到 $`s > \rho \log \rho - (\rho - 1)\log(\rho - 1)`$（$`\rho = 2p/\lambda > 2p`$），必然要求 $`q > 4p^2`$（永不可达素域 $`q = p`$），且在全部奇素数 $`p = 3..29`$ 上均被 Engine 2B 严格超越。

四个锚点的精确有理外包结果（由 `scripts/verify.py` 在 $`10^{44}`$ 整数刻度下零浮点验证）：

| 分支 | 切片参数 $`f`$ | 临界实数区间 | 整数锚点 $`q_0`$ | 首个覆盖域 | $`\theta`$ | $`\beta`$ | 紧约束 |
| --- | ---: | --- | ---: | ---: | ---: | ---: | --- |
| 正节约（$`\delta = 10^{-7}`$），$`p \ge 5`$ | $`389/500`$ | $`(1507.6859, 1507.6860)`$ | $`1{,}508`$ | $`1{,}511`$（素域） | $`0.643189`$ | $`0.559095`$ | `N1` |
| 正节约（$`\delta = 10^{-7}`$），$`p = 3`$ | $`2/3`$ | $`(1757.4800, 1757.4801)`$ | $`1{,}758`$ | $`3^7 = 2{,}187`$ | $`0.651310`$ | $`0.572050`$ | `G` |
| $`\delta = 1/24`$，$`p \ge 5`$ | $`3/4`$ | $`(249803.4151, 249803.4152)`$ | $`249{,}804`$ | $`249{,}811`$（素域） | $`0.712488780`$ | $`0.549236084`$ | `I` |
| $`\delta = 1/24`$，$`p = 3`$ | $`2/3`$ | $`(372898.7930, 372898.7931)`$ | $`372{,}899`$ | $`3^{12} = 531{,}441`$ | $`0.719701953`$ | $`0.559604323`$ | `G` |

---

## 第二部分：特征二 $`q \ge 2^{12} = 4{,}096`$、二次纤维与固定 $`q = 2`$（定理 II）

### 5　Berlekamp 留数、重根冻结反例与二次纤维 Betti 引理 1

在特征二中，记 $`f = f_* + M s^2`$，$`P = f M^3`$，$`Q_T = \sqrt{(Mf)'}`$，$`s = A(T^2) + T B(T^2)`$。利用 **Berlekamp 符号公式**与有理函数 $`R = T^3(P_2^3 + P_1 P_2 P_3 + P_1^2 P_4)/(P P_1^2)`$ 的有限一阶极点留数和，在 $`Q_T`$ 的单根 $`\tau`$（$`M(\tau) \neq 0, \beta = \tau^2`$）处精确得到二次纤维 Artin–Schreier 相位：

```math
\frac{M(\tau)^4}{P_{*,3}(\tau)} \frac{(B(\beta) + v)^3}{A(\beta) + \tau B(\beta) + u}.
\tag{5.1}
```

- **重根冻结的充分性与必要性反例**：令 $`J_T`$ 收入 $`Q_T`$ 的全部重因子幂及落在 $`M`$ 上的单因子。逐项核算 Hasse 导数赋值表明 $`J_T^2 \mid \Delta s`$（四次参数 $`w`$ 写成 $`\Phi(w) = w(T^2)^2`$ 时仅需 $`J_U \mid \Delta w`$）足以冻结全部坏根留数。反方向，在 $`\mathbb{F}_2[T]`$ 中取 $`Q_T = T^l(T^{2l} + T + 1)`$，$`f_* = 1 + T^2 + T Q_T^2`$，比较 $`s = 0`$ 与 $`s = T^{2l-1}`$：原点留数恰翻转 $`1`$（$`l = 2`$ 时两多项式均平方自由且符号相反），证明即使冻结至 $`2l-1`$ 阶亦不足够。
- **二次纤维高次消失的两个 Type-A 反例**：（1）在 $`\mathbb{F}_3`$ 系数下，单项 $`Y^3/X`$ 的 $`R^1_!`$ 具 3 阶几何单值，模 3 必有非零余不变量，取 $`D`$ 个互异 $`\beta_j`$ 经 Vandermonde 即得 $`H_c^{3D} \neq 0`$（$`D \ge 2`$ 时超过 $`2D+1`$）；（2）在 $`\overline{\mathbb{Q}}_3`$ 系数下，无相同分母的平行面相位 $`Y^3(1/X + 1/(X+1))`$ 在 $`\mathbb{F}_4`$ 上求和恰为 $`8`$，张量 $`2D-2`$ 自由坐标即得 $`H_c^{4D-2} \neq 0`$。
- **引理 1（二次纤维对数 SNC/Segre Betti 上界）**：对 $`d`$ 维空间中 $`K`$ 个极面、三次分子与二次整相位，经一般仿射切片特化、曲线 GOS 比较 $`b_c(U, \mathcal{L}_\psi(f)) \le b_c(U) + b_c(Y)`$、迭代吹起极面交层（证明星形细分下各层环面差向量生成饱和直和因子，在特征二仍有满秩微分）及对数 Gauss–Bonnet Segre 推前（每加一极面恰乘 $`(1+2H)/((1+H)(1+3H))`$），精确得到

```math
b_c \le B_{\mathrm{quad}}(d, K) = \sum_{i=0}^d \left\{ [u^i] \frac{1}{1-u} \left(\frac{1-u^2}{1-2u}\right)^K + 4 \sum_{j=0}^i \binom{K}{j} \right\},
\qquad
E_{\mathrm{quad}}(\rho) = \inf_{0 < u < 1/2} \frac{1}{u} \left(\frac{1-u^2}{1-2u}\right)^\rho.
\tag{5.2}
```

对 $`\mathbb{F}_4`$ 两极点样例 $`g = B^3/(A+B) + \omega^{-1}(B+1)^3/(A+\omega B+1)`$，由第一投影（$`\mathrm{SL}_2`$ Kloosterman 不可约单值消去 $`i > 2`$）与第二投影（Artin 导子野拉回计算 $`\mathrm{Sw}_{b_0} = 1, \mathrm{Sw}_\infty = 2`$ 给 $`h_c^2 \le 5`$）配前 6 个迹 $`(-1, 17, 71, -223, -3721, 4145)`$ 证得精确 $`\det(1 - T \mathrm{Fr}_4 \mid H_c^2) = 1 + T - 8T^2 - 32T^3 + 64T^4 + 1024T^5`$，4 次因子化为 $`4(x+x^{-1})^2 - 3(x+x^{-1}) - 7 = 0`$（两根 $`7/4, -1 \in [-2, 2]`$），确证纯重 2 与 $`h_c^2 = 5`$。

### 6　双段 Sawin + 迹切片引理 2 + 四次幂纤维：$`2^{19} \to 2^{12} = 4{,}096`$ 的 $`128\times`$ 突破

Conn (`2612.01091v1`) 的 $`2^{19}`$ 壁垒来自用 GRH 处理第一段（锁死 $`y < 1/2`$），被迫引入近对角 Fourier 分段。本稿彻底重构三段均衡：

1. **第一段（$`l \le yN`$，$`y = 3457/5000 = 0.6914`$）**：固定平方自由 $`A \mid F`$，对 $`G`$ 用 **Sawin Lemma 8.15** 的 $`\Lambda`$ 精细二项式界（成本函数 $`L(y) = 2^{y/(1-y)} C((1+y)/(1-y))`$，其中 $`C(r) = r^r/(r-1)^{r-1}`$）。
2. **第二段（$`l > yN, k \le zN`$，$`z = 159/250 = 0.636`$）**：固定 $`B, C`$，仅剩单变动符号 $`\mu(A)`$！先用精确卷积 $`\mu(A)\mathbf{1}_{(A, H) = 1} = \sum_{\mathrm{rad}(R) \mid H,\, R \mid A} \mu(A/R)`$ 切掉 $`\deg R > 10^{-6} N`$ 的尾部，小 $`R`$ 满足比值 $`(k+1)/(l - \deg R) < 23/25 = 0.92`$。同次情形直接用 **Sawin Lemma 8.15** 的 $`\mu`$ 界（**无 $`2^k`$ 因子**，成本 $`M(23/25) = C(48/2)`$）；相邻次 `G4` 需固定单个次首系数 $`[T^{l-1}]A = w`$，由**引理 2（特征无关的迹切片 Möbius 界）**完成：在 $`C_0^l \to (\mathbb{G}_m)^m \times \mathbb{A}^1`$ 上用坐标变换 $`v'_1 = v_1/(1 - b v_1)`$ 建立 étale 局部边界乘积证明 $`K`$ perverse 及仅 $`d, d+1`$ 两次非零，再用 $`t^{-1}(t^l F(1/t) - 1) = w`$ 退化控制 $`H_c^d`$，并逐项重算 Sawin §6 对称幂特征循环推前次数 $`\sum \frac{(r-1)!}{\prod w_k!}\prod k^{w_k} = \binom{l+r-2}{2r-3}`$ 控制 $`H_c^{d+1}`$。
3. **第三段双长项（$`l > yN, k > zN`$）**：公共自由长度 $`m_0 \ge y + z - 1 = 0.3274`$，最大补次 $`j/N \le 0.364`$。
   - **免 Fourier 补全的例外多胞体覆盖（Bounds 1, 3, 4）**：对强幂 $`P^2 \mid Q_1`$（$`x = \deg P / N > 0.01`$），直接用 **Bound 1**（$`x \le m_0/2 - 0.002`$）、**Bound 3**（$`x \ge v + 0.002`$）与**半线性 Bound 4**（计入移动目标 $`H`$ 的真实度 $`(D_0 - d_2)_+/N \le j/N`$，指数 $`e_4 \le \max(k_2 - 2x, -x) + (\min(x, k_2) + j/N)/12 < -0.10`$）全覆盖整个参数多胞体，完全不需要 Conn 原稿的 Bound 5 与固定 $`h`$ 限制！
   - **互素容斥、四次幂纤维与整数证书**：按 $`E \mid \mathrm{rad}(H)`$ 容斥（小 $`E`$ 直接并入 $`U = T^2`$ 模数 $`Q_0`$，不增额外超平面），写 $`u = u_{\mathrm{odd}} + T^2 A(T^4) + w(T^2)^2`$，自由维 $`D' > 0.0818 N`$，穿孔比 $`K/D' < 49/4 = 12.25`$，不活跃比例 $`\le (C(12.25)/q)^{J_0}`$。三条精确整数证书：

```math
(b^b 2^h)^t < 2^{6ct - 1} \bigl(c^c (b-c)^{b-c}\bigr)^t, \qquad
(b, c, h, t) \in \bigl\{(8457, 1543, 3457, 1),\; (24, 1, 0, 500),\; (49, 4, 4, 125)\bigr\}
\tag{6.1}
```

逐一验证三条每自由坐标二进制成本 $`5.99711, 5.99718, 5.99685 < 6 = a/2`$，闭合 $`a = 12`$（$`q \ge 4{,}096`$），且全局扫描证实此三段包络在 $`a = 11`$ 严格失败。
4. **不依赖引理 2 的 $`q \ge 2^{13}`$ 备份（§5.1）**：取 $`y = 0.715, z = 0.54`$，第二段改用单符号四次幂纤维，配合 Bounds 1–5 覆盖全部 $`N < n \le (1 + 10^{-8})N`$。
5. **固定 $`q = 2`$（定理 C 与 Du 推论）**：由精确 Farey 球 $`L = \lfloor n/2 \rfloor`$ 与 Hayes 乘性 RH 得 $`B_l = M_l + O(n 2^{l/2 + \lceil n/2 \rceil / 2})`$，经 Parseval 与奇异级数尾界证得无表示数 $`\ll n^3 2^{3n/2 - m}`$（涵盖 `G1` 与 `G4` 任意 $`n/2 < m \le n`$）；另证明前缀受限切片 $`b \le (1/5 - \varepsilon)n`$ 的幂省例外集，以及调用 **Du (`2612.01386v1`, Cor. 5.3)** 的平方斜率定理删去双长项短互补角 $`i + j \le \eta n / 2`$（$`\eta = 1/(8 \cdot 9000 \cdot 8^3)`$）。

---

## 第三部分：固定素域 $`q = 3`$ 掩码 Hankel、精确净谱与 Bruhat–Tits 障碍（定理 III）

### 7　`Q3a`：两个平均、$`D = 1`$ 钩层不可约性、$`\mathrm{SL}_2`$ 反模型与 $`m = 5`$ 精确证书

1. **空间平均 vs 扩域时间平均**：对固定 $`(m, n)`$，Keating–Rudnick 空间方差 $`\mathbb{E}_a \lvert S_a - \bar{S} \rvert^2 / Q^D \to \min(n, m-1)`$ 测的是几何 $`\operatorname{End}`$ 不变量上的 Frobenius 迹而非纤维秩；对固定基域对 $`(a, b)`$（$`M_{D+1} = 0`$），扩域平均极限为 $`\sum_{\lvert \alpha \rvert = 3^{D/2}} \lvert c_\alpha \rvert^2 \in [M_D, M_D^2]`$。
2. **$`D = 1`$ 钩层几何不可约性（$`m \ge 8`$）**：利用 Hasse 导数 jet 余维计数证明简单分歧开集补集的余维 1 层仍有满单值 $`S_n`$，结合 **Katz 平方自由导子等分布**与 Schur 正交性得 $`\mathbb{E}_a(A_j - \bar{A}_j)\overline{(A_l - \bar{A}_l)}/Q \to \delta_{jl}`$，推出 $`H_j`$（$`2 \le j \le m`$）几何不可约、两两非同构且非常值。同时构造 $`\mathrm{SL}_2`$ 反模型 $`\mathrm{Sym}^N \oplus (-\mathrm{Sym}^{N-2})`$（两不可约正交辛表示，但在每个环面元上带符号净谱仅剩秩 2 的 $`z^{\pm N}`$），严格界定“不可约 + 正交”的逻辑边界。
3. **$`m = 5, n = 6, D = 1`$ 精确证书（$`g = T^5 + 2T + 1, a = 2, b = 4`$）**：四个 GOS 权 1 秩为 $`b_2 = 20, b_3 = 40, b_4 = 30, b_5 = 8`$（总原始秩 $`196`$）。由 $`s = 1..18`$ 钩计数通过 Newton 恒等式完全确定 $`j = 2, 4, 5`$ 特征多项式（两侧已知因子全互素，仅剩 $`X - 3`$ 可除对面未知 $`j = 3`$ 实变量多项式），对 $`j = 3`$ 剩余的四个整数未知系数遍历模 11 的全部 $`11^4 = 14{,}641`$ 组（最大 gcd 次数 $`\le 3`$，恰 16 组达 3），再对全部可能的整数二、三次公共因子用 **Laguerre–Turán 实根判据** $`(P')^2 - P P'' \ge 0`$（在 $`i/10, \lvert i \rvert \le 35`$ 处纯整数检验）彻底排除全部二次与三次公共因子，证得实变量 gcd 至多一次，故精确有 $`M_1 = M \in \{192, 196\}`$。

### 8　`Q3b`：无条件零 Betti 奇异掩码 Hankel 四圈界与 Cauchy–Binet 滞后恒等式

1. **有理分式精确参数化与正规跳长**：对任意非奇异前 $`2k`$ 个矩，唯一首一 $`k`$ 次 $`P`$ 与 $`\deg u < k`$ 使 $`u/P`$ 匹配前 $`2k`$ 项，且由反对角基准迹配对直接得

```math
\Delta_k = (-1)^{\binom{k}{2}} (u / P)_2, \qquad (u / P)_2 = \chi_3\bigl(\mathrm{Res}(P, u)\bigr).
\tag{8.1}
```

若级数首次在 $`S_t`$（$`t \ge 2k`$）偏离 $`u/P`$，则下一个正规下标恰为 $`t - k + 1`$，故事件 $`J_K = k \ge 1`$ 恰等价于 $`u/P`$ 匹配前 $`L = K + k`$ 个矩（最多只读至 $`S_{2K-2}`$）。
2. **完整分母二次 Gauss 和界**：令 $`G(C, P) = \sum_{u \bmod P} (u/P)_2 E(Cu/P)`$，$`a_C(P) = G(C, P) / ((-1)^{\binom{k}{2}}(i\sqrt{3})^k)`$。由二次互反 $`a_C`$ 严格乘性，逐素幂精确算出偶幂 Ramanujan 和与奇幂剩余域符号，经函数域 RH（对数导数截于 $`j = \lfloor \log_3 K \rfloor`$）与 Cauchy 估计证得：对 $`C \neq 0`$ 非常数倍平方，$`\lvert \sum_{P \in \mathcal{M}_k} G(C, P) \rvert \le 3^{k + o(K)}`$；其余至多 $`3^{3k/2 + o(K)}`$（在 `scripts/verify.py` 中已对 $`k = 1..5`$ 全部 $`19{,}683`$ 个 $`\mathbb{Z}[\zeta_3]`$ 精确 DFT 频率逐一验证）。
3. **三元 Newton 约束 + 平方折叠 + 深单位线性化**：固定前 $`r`$ 个自由系数，允许矩对偶空间 $`\mathcal{D}`$ 由 $`1, \ldots, T^r`$ 及 Frobenius 关系 $`T^{3i} - T^i`$ 生成，满足 $`\lvert \mathcal{D} \rvert \le 3^{L/3 + 2r/3 + O(1)}`$ 与平方计数 $`\#\{C \in \mathcal{D} : C = \lambda v^2\} \le 3^{r/2 + o(K)}`$（由三倍指标折叠引理得）。于是条件均值界为 $`3^{o(K)}(3^{-K/3 + 2r/3} + 3^{-K/2 + r/2})`$。高导子 $`r`$ 由深单位变换 $`f \mapsto f(1 + u)`$（$`u`$ 仅在 $`r/2 < i \le r, 3 \mid i`$ 自由）线性化给出 $`3^{-r/6 + O(1)}`$。在 $`r = 2K/5`$ 平衡即得 $`\max \lvert \widehat{\psi} \rvert \le 3^{-K/15 + o(K)}`$，经 Parseval 证毕 `(0.4)`！
4. **Cauchy–Binet 滞后恒等式与目标平均定理**：对偶次平方自由 $`F`$，设 $`V = (F')^{-1} \bmod F`$，$`V/F = \sum Y_i T^{-i-1}`$，由互补根子集的 Vandermonde 比值与 Cauchy–Binet 展开证得 $`\Delta_{d-l}\Delta_d = \chi_3 \det(Y_{i+j})_{i,j<l}`$，在自由矩模型下导出精确期望 $`m_l = (-1)^{l/2}(2/3)3^{-l/2}`$（偶 $`l`$）。对均匀低 $`2h`$ 位的目标 $`H_0`$，按 Hankel 双线性矩阵秩 $`R`$ 与核多项式 $`g`$（$`\deg g \le R`$）分解，借模 $`g`$ + 顶 $`h`$ 位 Hayes 特征 RH 证得目标平均半程界 $`\mathbb{E}_{H_0}\lvert \mathbb{E}_{m,n} \mu w \rvert^2 \le 3^{-h + o(h)}`$。

### 9　`Q3c`：Bruhat–Tits 转移算子、第二步反例、熵壁垒与剩余 Type-B 接口

1. **单轨 Haar 精确 Fredholm 行列式**：在 $`T^{-1}\mathbb{F}_3[[T^{-1}]]`$ 的 8 态（两次余式次数奇偶与首项符号）有符号欧氏转移矩阵上，直接消元得

```math
\det\bigl(I - M(z)\bigr)
= \frac{3(z^2 - 3)(z^2 + 9)(9 + 6z - z^2)(z^2 + 6z - 9)}{(z^2 - 9)^4},
\tag{9.1}
```

主零点 $`z_0 = 3(\sqrt{2} - 1)`$，对应累计降次主衰率 $`\rho_1 = (1 + \sqrt{2})/3 = 3^{-0.197739\ldots}`$。
2. **真实 $`F'/F`$ 的第 2 步 Type-A 证伪**：当 $`3 \nmid d`$ 时，第一步近似 $`S_0/(T - c)`$（$`c = S_1/S_0`$）的预测矩 $`S_0 c^i`$ 自动满足 $`S_{3i} = S_i`$，故首次失配不可能发生在 3 的倍数处，**代数上彻底禁止 $`D_2 = 2`$**（在 $`h = 4`$ 穷举 6,561 格与 $`h = 7`$ 穷举 4,782,787 格中计数均为精确 `0`）。
3. **双轨同步与熵壁垒**：对 $`r = \deg(m_1 - m_2), L = h - r`$，两式共享前 $`L - 1`$ 个自由系数与矩，凡满足 $`s_i + s_{i-1} \le L`$ 的精度时钟恒有 $`e_1 e_2 = +1`$；且固定 $`(m_1, m_2)`$ 后支撑至多 $`3^h`$，而两条独立 Haar 完整商柱至累计降次 $`s`$ 的测度为 $`3^{-4s}`$，故完整商独立性在 $`s > h/4`$ 处即告崩塌（质量 $`\le 3^{h - 4s}`$）。
4. **修复终端号与剩余 Type-B 接口**：在终端除法补回 $`(-1)^{ab}`$（见证 $`h = 4, m = T^4, n = T^4 + T^3 + 2T^2, F = T^8 + 2T^7 + T^6 + T + 1`$）后，$`k = 1`$ 精确满足 $`T_4(\mu) = \sum_i (\sum_n \mu(F_{in})^2)^2 + Q^2(Q-1)C_1`$。开放缺口清晰归结为非对角带符号尾碰撞和 $`\sum_{i \neq j}\sum_{n \neq n'} e_{in} e_{jn} e_{in'} e_{jn'} \mathbf{1}_{t_{in} = t_{in'}} \mathbf{1}_{t_{jn} = t_{jn'}} \ll Q^{7/2 - \delta}`$，或等价地由 `(0.4)` 承接的尾协方差界 $`\mathbb{E}_{i,j} \lvert \mathrm{Cov}_n(X_i X_j, \beta_i \beta_j) \rvert^2 \ll Q^{-\eta}`$。

---

## 第四部分：固定三元域 $`\mathbb{F}_3[t]`$ 指数两点 Chowla 与等次数 `1+1` / 孪生素式双侧千分之一界（定理 IV–V）

### 10　固定 $`\mathbb{F}_3[T]`$ 指数两点 Chowla 与 $`18(d+e) \le (1-\eta)n`$（定理 IV 摘要）

在固定三元域 $`\mathbb{F}_3[T]`$ 上，利用特征 3 下的 Frobenius 打包 $`L = b_0^3 + T b_1^3 + T^2 b_2^3`$、Hasse 导数 Wronskian 叉积恒等式、局部 $`u \mapsto u^{-9}`$ 轨道和 $`-1`$、Adolphson–Sperber (1989) / Denef–Loeser (1991) 非退化二维 Laurent 环面指数和界 $`\lvert \sum_{(K^\times)^2}\psi(\kappa/(s^2 t) + a_0 s + b_0 t)\rvert \le 4\lvert K\rvert`$、两群素见证方差多面体以及特征 3 上限缩至 $`\ker(\phi)`$ 的带扭转合数模 $`4m`$ 边界 Burgess 估计，无条件证得任意酉加性特征 $`\psi`$ 扭转下 $`18(d+e) \le (1-\eta)n`$ 的宏观双除数指数消去（特化 $`d = e = 0`$ 即得逐点指数两点 Möbius / Liouville Chowla）、$`19(d+e) + 6\min(d,e) \le (1-\eta)n`$ 的固定级数指数消去、单行四分支与 $`[0, 1/6-\sigma]^2`$ 四项 Selberg 筛 $`O((\log n / n)^4)`$，以及小斜率非比例线性型 $`(aX+b, cX+d)`$ 的指数消去与保留矩阵 $`2 \to 2`$ 算子范数幂省。该定理的独立论文、零浮点核验与 Lean 4.36.0 代数/组合/算子范数形式化脊柱已归档于公开伴随仓库 `OurGoldbachProofs/fq-char3-exp-two-point-chowla`。

### 11　固定 $`\mathbb{F}_3[t]`$ 等次数 `1+1` 的等次化、四处铰链换席复核与平方前固定公共因子引理

令 $`q = 3`$，$`V_m = \mathbb{F}_3[t]_{<m}`$，$`y = \lfloor \kappa N \rfloor`$。在首一 $`N`$ 次等次数对 $`X + \lambda Y = F`$（$`\lambda = \pm 1,\; F \in \mathcal{F}_{N,\lambda}`$）上，设 $`\mathcal{P}`$ 为赋予每对互素无平方粗糙对质量 $`N^2 / (3^N \mathfrak{S}_3(F))`$ 的经验模式测度，$`\Lambda`$ 为相应粗糙连续对照测度，$`\mathcal{D} = \mathcal{P} - \Lambda \otimes \Lambda`$，$`\mathbf{p}`$ 为单部件素数指标。只需在先令 $`N \to \infty`$ 再令 $`\kappa \downarrow 0`$ 的意义下（记作 $`o_*(1)`$）一致控制 $`\lvert \mathcal{D}(\mathbf{p}, \mathbf{p})\rvert`$。

1. **等次数首项消失补丁与四处核心铰链复核**：
   - 在 Sihan Chen (`hexagon:2612.01695v1`, §§11–19) 框架的等次数移植中，对 $`3 \mid (N - s_D)`$ 的自由顶位，由于 $`W(D, A)/D^2 = (A/D)'`$ 的 Laurent 首项次数恒不能 $`\equiv -1 \pmod 3`$，故 $`L_{\mathrm{act}} = s_D + N - 1`$ 代数上不可能；当高位固定系数全零（涵盖 $`F = 1`$、$`F = 2t^N\ (3 \mid N)`$、$`F = G^3`$ 及退化导数 $`D' = 2`$）时，固定次顶位 $`[t^{s_D+N-2}]H_i = \alpha \in \mathbb{F}_3^\times`$ 保留精确比例 $`2/3`$ 且重数恒为 $`3^{(N-s_D-i_0)/3}`$。在 $`F' = 0`$ 且 $`\pi \nmid DF`$ 处仍有 $`W(D, F) = -D'F \pmod \pi`$，局部单根概率精确为 $`\lvert \pi\rvert^{-1}(1 - \lvert \pi\rvert^{-1})^2`$。
   - **特征 3 起点大平方剔除的必要性反例**：在 §18 双行分组中，若删去起点大平方剔除，取互异二次素式 $`\pi_1 = t^2+1, \pi_2 = t^2+t+2, \pi_3 = t^2+2t+2`$ 并置 $`B_\alpha = \pi_1\pi_3 \ne B_\beta = \pi_2\pi_3`$、$`C_{2,\alpha} = \pi_2^2, C_{2,\beta} = \pi_1^2`$，则 $`L_\alpha / L_\beta = (\pi_2/\pi_1)^3`$ 满足导数为零却 $`B_\alpha \ne B_\beta`$；保留起点去平方后，$`\operatorname{ord}_\pi(L_\alpha / L_\beta) \in \{-1, -2\} \not\equiv 0 \pmod 3`$ 强制 $`B_\alpha = B_\beta`$。
   - 特征 3 下 §12 宽带 $`3s - u < 1`$、§16 边缘带 $`8s + 5u > 6`$ 与**广义奇长度删除引理**（当 $`e \le 0.45,\; 4e < 1+a,\; 3a+2l > 1`$ 时，取 $`d_0 = (1-a)/2 + \delta_1`$ 删去含 $`< d_0`$ 部件的 $`X`$ 后剩余必有 $`\#S = \#(X \setminus S) = 1 \implies 1 - \mu(X) = 0`$）将 $`0 \le u \le s \le 1/2`$ 全部压减至不相交区间 $`A = [0.453, 1/2]`$ 与 $`B = [0.362, 0.437)`$ 内顶点为 $`(5/11, 4/11), (11/23, 10/23), (1/2, 2/5), (1/2, 3/8)`$ 的微型四边形 $`Q`$（面积 $`71/40480 \approx 0.001754`$）。同时证实原稿 §12、§16、§18 三条边界在各自解析机制下均紧。

2. **核心新引理：平方前固定公共因子引理（改进 §18 至 $`v + 2u - \ell \le (1-\delta)N`$）**：
   设 $`X = EA`$（$`E`$ 为所选最小素因子，$`\deg E = v`$），$`Y`$ 的有符号标记分解为 $`J = LM`$（$`\deg J = u,\; \deg L = \ell,\; w = u - \ell`$）。只要固定余量 $`\delta > 0`$ 下满足

```math
v \le u, \qquad v - \ell \ge \delta N, \qquad v + 2u - \ell \le (1 - \delta)N,
\tag{11.1}
```

   则相应带号 $`\mu(Y)`$ 标记和与 $`X`$ 端独立有界模式权的 $`\mathcal{D}`$ 配对为 $`o_*(1)`$。

   *证明要点*：先按加权测度 $`\sum_L q^{-\ell}\mathbb{E}_{A \in \mathcal{M}_{N-v}}`$ 在 $`(L, A)`$ 上作 Cauchy–Schwarz，把 $`L`$ 的 $`q^\ell`$ 个选择与 $`E_1 \equiv E_2 \pmod L`$ 精确抵消，归一化行权恰为 $`q^{-2v - w_1 - w_2}`$，对角 $`E_1 = E_2`$ 仅费 $`q^{\ell-v} \le q^{-\delta N}`$，共享素因子 $`P = (M_1, M_2)`$ 之和 $`\sum_{\deg P > y} \lvert P\rvert^{-2}`$ 指数小。余行长度 $`m = N - v - \ell - w_1 - w_2 \ge \delta N`$ 满足

```math
A = A_0 + L M_1 M_2 x\ (x \in V_m),\quad
C_1 = C_{10} - \lambda^{-1} B' x,\quad
C_2 = C_{20} - \lambda^{-1} B x,\quad
B' C_2 - B C_1 = \lambda^{-1} F(E_1 - E_2)/L,
\tag{11.2}
```

   其中 $`B' = E_1 M_2,\ B = E_2 M_1`$。对奇异乘积 $`\prod_{\pi \mid E_1 - E_2}(1 + O(1)/\lvert\pi\rvert)`$ 展开为平方自由 $`H`$，对 $`\deg H \le \delta N/2`$ 在同余类 $`E_1 \equiv E_2 \pmod{LH}`$ 中调用支撑至 $`\lfloor(v-\ell-\deg H)/2\rfloor`$ 的平方筛，由 CRT 精确均匀性得每 $`L`$ 的两素槽上界 $`O_\delta(q^{2v-\ell}/v^2)`$。在行密度碰撞估计中，固定 $`E_2`$ 后，由指定单位 $`\zeta = \lambda^{-1} F(E_1 - E_2)/(E_1 J_2) \pmod{E_2 M_1}`$ 模 $`E_2`$ 得 $`\widetilde{J}_2 \equiv J_2 \pmod{E_2}`$（因 $`u_2 \ge v`$ 至多 $`q^{u_2-v}`$ 种），$`\widetilde{L} \mid \widetilde{J}_2`$ 仅 $`O_\kappa(1)`$ 种，$`\widetilde{E}_1 \equiv E_2 \pmod{\widetilde{L}}`$ 至多 $`q^{v-\ell}`$ 种；若交叉分子 $`\Delta_{\mathrm{cross}} = (E_1 - E_2)\widetilde{E}_1\widetilde{J}_2 - (\widetilde{E}_1 - E_2)E_1 J_2 \ne 0`$ 则 $`M_1 \mid \Delta_{\mathrm{cross}}`$ 仅 $`q^{o(N)}`$ 种，若 $`\Delta_{\mathrm{cross}} = 0`$ 且 $`\widetilde{E}_1 \ne E_1`$ 则模素式 $`\widetilde{E}_1`$ 强制 $`\widetilde{E}_1 \mid J_2`$（$`O_\kappa(1)`$ 种并唯一确定 $`\widetilde{J}_2`$），从而证得

```math
q^{-v - w_1}\sum_{E_2, M_1}\sum_z \nu_B(z)^2 \le q^{-v - w_2 + o(N)}.
\tag{11.3}
```

   随后引入 $`z \in V_c`$ 并按**未平移**的 $`(C_1, E_1, M_2)`$ 分组（总容量 $`P_0 = q^{N+v-\ell}`$，组数 $`\le P_0 q^{-\Delta}`$，与 $`(D, R)`$ 严格无循环），消去公共因子 $`\mu(C_1 - \lambda^{-1}E_1 M_2 D_* z^3)`$；起点去平方后导数比为零强制 $`B_\alpha = B_\beta`$，再由粗糙无平方 $`L \mid E_1 - E_2 \ne 0`$（$`2^{O(1/\kappa)}`$ 种）恢复 $`L`$ 与 $`A, x`$，其余对由对数导数差与 Pellet 二次特征子群差分收束，证毕 `(11.1)`。

### 12　共享并集平方筛、分段自适应双中心、光滑半次条带与 `[0.999049, 1.000951]` 精确有理认证

记 $`Z_I^c(X) = -\mu(X)\sum_{m(S) \in I}' \mu(S)(c - m(S))`$，$`T_I(X) = -\mu(X)\sum_{m(S) \in I}' \mu(S)`$（$`1/2`$ 取半权）。

1. **双中心完全解耦与 $`[0.362, 0.37499)`$ 整段消去**：因 $`T_A`$ 对 $`B`$ 上任意标量有符号权均消失且 $`T_B`$ 对 $`A`$ 亦然，可固定单一 $`c_B`$ 并允许每个 $`B`$ 切片 $`I`$ 独立选用最优中心 $`c_A(I)`$，化归为估计 $`2\sum_I \mathcal{D}(Z_A^{c_A(I)}, Z_I^{c_B})`$。对 $`I = [0.362, 0.37499)`$，在 $`X`$ 端恢复 $`\mathbf{p}`$、取 $`d = 0.250010`$（满足 $`3d < 1,\; d + 2(0.37499) < 1`$）删小部件后套用 $`Q_0 = \frac{2}{3} - \frac{1}{3}\mu(X) - \frac{1}{3}(N_1 + N_2)`$，整段精确消去为零。
2. **中等子集删去与共享并集平方筛 $`W_H`$**：在留存矩形 $`[a, b) \times [l, e) \subset [0.453, 0.499998) \times [0.37499, 0.437)`$ 上，置 $`d_Y = 1 - 2b - 10^{-6}`$、$`M = \lceil(1-a)/(2\cdot 10^{-6})\rceil\cdot 10^{-6}`$、$`D = 1 - 2e - 2\cdot 10^{-6}`$、$`L = M - D`$。先限制标记 $`U`$ 各部分 $`\ge d_Y`$，再用 `(11.1)` 删去含子集质量 $`\ell \in (L, D)`$ 的坏标记 $`U`$（仅在被删项中把 $`-\mu(X)`$ 换为 $`1-\mu(X)`$，保留原 $`X`$ 有符号测试进入下一步）。随后对保留的 $`U`$ 在未标记补集 $`Y \setminus U`$ 上插入平方筛 $`W_H = (\sum_{T \subseteq Y\setminus U}\mu(T)(1 - m(T)/H)_+)^2`$（$`0 < H < d_Y,\; 6H + 2e < 1,\; R + 2H < d_0 := 1 - 2e - 2H - 10^{-6},\; d_X := d_0 + r < l`$）。展开平方得两份标记之并 $`T = T_1 \cup T_2`$（质量 $`t \le 2H,\ \lvert\alpha_H(T)\rvert \le 3^{\#T}`$），因 $`\max T < H < d_Y \le \min U_0`$，$`T \sqcup U_0`$ 严格不交且可唯一解码：在 $`v < d_0`$ 段共享 $`T`$、在 $`d_0 \le v < d_X`$ 段共享 $`T \sqcup U_0`$ 调用 `(11.1)`，在线性阶段即把全部 $`v < d_X`$ 删净，随后重新合起非负平方 $`W_H`$ 并取绝对值转移至对照测度；因 $`Y \setminus U`$ 未受 $`d_Y`$ 与中等子集删剪，原 $`1/H + o_*(1)`$ 上界完全保持。
3. **纯整数向外取整求积（已修补 $`2L < D`$ 空小表尺度因子）**：在 77,688 个细网格矩形（$`s \in [0.453, 0.499998)`$ 五段加密至 $`10^{-6}`$，$`u \in [0.37499, 0.437)`$ 步长 $`0.00025`$）中，38,505 格直接归零，34,637 格走 $`2L < D`$ 分解（精确计入空小表项 $`P_0 / l`$ 的完整尺度 `UNIT * SCALE * old`），4,544 格走 $`2L \ge D`$ 正系数分部求和，2 格保留基本代价。在最优中心 $`c_B = 159/400 = 0.397500`$ 处，单向中间区域代价严格认证上界为

```math
\sum_{a,l} P_{a,l}\, J(a, b; c_A(I))\, J(l, e; c_B) \;\le\; \frac{473{,}725}{10^9}.
\tag{12.1}
```

4. **半次条带 $`[0.499998, 0.5]`$ 的无奇点 $`C^2`$ 样条界**：令 $`a_* = 0.499998`$。对 $`s \in [a_*, 0.5]`$，$`u \ge 0.40025`$ 落入 $`8a_* + 5u > 6`$、$`u \le 0.37499`$ 落入 $`4u < 1 + a_*`$，故可把 $`Y`$ 权光滑延拓为 $`w(t) = (c_B - t)\chi(t)`$（在 $`[0.35, 0.41]`$ 为 1，在 $`[0.32, 0.35]`$ 与 $`[0.41, 0.44]`$ 为三次样条 $`P(x) = 3x^2 - 2x^3`$），在 $`X`$ 端删去 $`\min X < 0.119`$，并在 $`Y`$ 端取等三阈值 $`z = 0.0199`$ 调用附录 A 光滑筛（$`M_0 \le 398`$）。对 $`c_B = 159/400`$ 精确有理积分（完整计入 $`w''`$ 在 $`0.32, 0.35, 0.41, 0.44`$ 四处跳跃与 $`w'''`$ 内部变号点）认证：$`\lVert w\rVert_1 \le 0.002377 < 0.012`$、$`\lVert w'\rVert_1 \le 0.21 < 0.32`$、$`\lVert w''\rVert_1 \le 13 < 44`$、精确全变差 $`\operatorname{Var}_{\mathbb{R}}(w'') \le 2517.37 < 6534`$，得单向半次条带界 $`< 1{,}375 / 10^9`$，彻底消除了无截断 $`W_H`$ 在 $`s \to 1/2^-`$ 的 $`1/\varepsilon`$ 奇点。合并两方向得

```math
2 \cdot \left(\frac{473{,}725}{10^9} + \frac{1{,}375}{10^9}\right)
\;\le\; \frac{950{,}198}{10^9}
\;<\; \frac{951}{10^6}
\;<\; \frac{1}{1000},
\tag{12.2}
```

   即证 `(0.5)`。全部有限域代数验证（176 条行恒等式、960 次 $`L`$ 恢复、20 个 $`\Delta_{\mathrm{cross}} = 0, \widetilde{E}_1 \ne E_1 \Rightarrow \widetilde{E}_1 \mid J_2`$ 碰撞见证）、网格求积与精确有理样条变差均已在零浮点标准库脚本 [`scripts/verify_f3_equal_deg_1p1.py`](scripts/verify_f3_equal_deg_1p1.py) 中通过 AST 门禁与双次隔离回放验证（[`scripts/verify_f3_equal_deg_1p1.log`](scripts/verify_f3_equal_deg_1p1.log)）。

---

## 13　诚实边界与复核清单

- **已证范围**：
  - **定理 I–III**（奇特征全素数幂与素域 $`q \ge 1{,}511`$ 及 $`\delta = 1/24`$ 于 $`q \ge 249{,}811`$；特征二 $`q \ge 2^{12}`$ 统一覆盖 `G1–G4`、引理 1/2、$`q \ge 2^{13}`$ 备份、固定 $`q = 2`$ 定理 C 与 Du 双长角推论；固定 $`q = 3`$ 零 Betti 掩码 Hankel $`T_4 \ll Q^{4-1/15+o(1)}`$、目标平均退相关、Cauchy–Binet 恒等式、$`m=5`$ 证书 $`M_1 \in \{192, 196\}`$ 与 Haar 转移反例）：完整论文见 [`paper/main.pdf`](paper/main.pdf)（39 页），由零第三方依赖 [`scripts/verify.py`](scripts/verify.py) 完成双回放逐字节验证。
  - **定理 IV**（固定 $`\mathbb{F}_3[T]`$ 指数两点 Möbius / Liouville Chowla 与 $`18(d+e) \le (1-\eta)n`$）：完整证明、零浮点核验与 Lean 4.36.0 代数/组合/算子范数形式化脊柱见公开伴随仓库 `OurGoldbachProofs/fq-char3-exp-two-point-chowla`。
  - **定理 V**（固定 $`\mathbb{F}_3[t]`$ 等次数二元强哥德巴赫与孪生素式一致双侧千分之一界 **`[0.999049, 1.000951]`**）：完整纸面证明见本手稿第四部分（§§11–12），由纯标准库零浮点脚本 [`scripts/verify_f3_equal_deg_1p1.py`](scripts/verify_f3_equal_deg_1p1.py) 完成独立双回放验证（暂未另起独立 LaTeX 论文，未作 Lean 4 形式化）。
- **明确开放边界**：（1）固定 $`\mathbb{F}_3[t]`$ 等次数 `1+1` 与孪生素式从 **`[0.999049, 1.000951]`** 闭合至精确渐近 **`1 + o(1)`** 及有效起始次数 $`N_0`$ 仍开放；（2）其余小奇素数域 $`5 \le q \le 729`$（注：Sihan Chen `2612.01695v1` 给出了奇素数域相邻次数 $`(n, n-1)`$ 下界，但等次数精确渐近与特征二固定 $`q \le 2^{11}`$ 精确渐近仍开放）；（3）固定 $`q = 3`$ 完整全深度 $`T_4 \ll Q^{4-\delta}`$ 以及整数逐点强哥德巴赫 `1+1` 仍为开放 Type-B 问题；（4）本目录未经过独立期刊同行评议。

---

## 第五部分（2026-12-16 就地增补）：固定 $`\mathbb{F}_3[t]`$ 掩码 Hankel $`K < \frac{3}{5}h + 1`$ 突破、等次数 `1+1` 素因子与中间导体全消及条件 `FF-AL-Kuznetsov(θ=0)` 谱归约

### 14　定理 III 升级：导体分层紧框架、无进位 $`u \leftrightarrow 3u`$ 折叠 Parseval、超越半程 $`K < \frac{3}{5}h + 1`$ 与直接四重 MUB 障碍公式

本节将 §8 的无条件掩码 Hankel 四圈界从半程 $`2K - 2 \le h`$、幂省指数 $`1/15`$ 升级至**超越半程 $`K < \frac{3}{5}h + 1`$、半程指数 $`1/6`$ 与峰值指数 $`2/11`$**，并给出直接四重 MUB 展开的精确五类陪集度数公式。

#### 14.1　横截紧框架恒等式、首壳层精确 MUBs 与零填充税（消除 $`3^{2c}`$ 损失）

设 $`N = 2h,\ Q := 3^h`$，对任意深度 $`K \ge 1`$，定义特征 3 最高活跃非三倍矩下标与超出半程导体余量：

```math
t(K) := \max\bigl(\{0\} \cup \{1 \le u \le 2K - 2 : 3 \nmid u\}\bigr), \qquad
L := \max\bigl(h, t(K)\bigr), \qquad
c := L - h \ge 0.
\tag{14.1}
```

反转首一多项式 $`m(T) = T^h + m_1 T^{h-1} + \cdots + m_h \in \mathcal{M}_h`$ 经映射 $`\iota(m)(z) := 1 + m_1 z + \cdots + m_h z^h \bmod z^{L+1}`$ 单射嵌入截断单位阿贝尔群

```math
G_L := \bigl(1 + z\mathbb{F}_3[z]/(z^{L+1})\bigr)^\times
= \prod_{\substack{1 \le j \le L \\ 3 \nmid j}} \langle 1 + z^j \rangle, \qquad \lvert G_L \rvert = 3^L = Q \cdot 3^c.
\tag{14.2}
```

记嵌入子集 $`S_h := \iota(\mathcal{M}_h) \subset G_{h+c}`$（$`\lvert S_h \rvert = Q`$），子群 $`U_{h, h+c} := \{f \in G_{h+c} : f \equiv 1 \pmod{z^{h+1}}\}`$（$`\lvert U_{h, h+c}\rvert = 3^c`$），低导体特征块 $`\mathcal{B}_0 := \{\chi \in \widehat{G}_{h+c} : r(\chi) \le h\} \simeq \widehat{G}_h`$（$`\lvert\mathcal{B}_0\rvert = Q`$），以及外导体壳层 $`\mathcal{C}_{h+k} := \{\chi \in \widehat{G}_{h+c} : r(\chi) = h + k\}`$（$`1 \le k \le c`$，$`\lvert\mathcal{C}_{h+k}\rvert = 2 \cdot 3^{h+k-1}`$）。对指标傅里叶变换 $`\widehat{\mathbf{1}}_{S_h}(\chi) := \sum_{x \in S_h} \chi(x)`$：

1. **横截块正交与壳层紧框架分解**：因为 $`S_h`$ 恰为商映射 $`G_{h+c} \twoheadrightarrow G_h`$ 的精确横截代表系，对一切 $`1 \le r(\chi) \le h`$ 恒有 $`\widehat{\mathbf{1}}_{S_h}(\chi) = 0`$，而在每个商陪集 $`\mathcal{B}_0 \cdot \theta`$（$`\theta \in \widehat{U}_{h, h+c}`$）上限制映射给出 $`\ell^2(\mathcal{M}_h)`$ 的一组标准正交基 $`V_\theta \in \mathrm{U}(Q)`$。因此对任意向量 $`u : \mathcal{M}_h \to \mathbb{C}`$ 及 $`w(\chi) := \sum_{m \in \mathcal{M}_h} u(m)\overline{\chi(\iota(m))}`$，恒有精确能量守恒：

```math
\sum_{\chi \in \mathcal{B}_0} \lvert w(\chi)\rvert^2 = Q \lVert u\rVert_2^2, \qquad
\sum_{\chi \in \mathcal{C}_{h+k}} \lvert w(\chi)\rvert^2 = 2 \cdot 3^{k-1} Q \lVert u\rVert_2^2 \quad (1 \le k \le c).
\tag{14.3}
```

   式 `(14.3)` 完全消除了朴素零填充在低导体块 $`r \le h`$ 上附带的 $`3^{2c}`$ 膨胀税。
2. **首壳层精确互无偏基（MUB）与高壳层 Weil 短区间界**：在 $`r = h + 1`$（$`k = 1`$）壳层上，每个特征在短区间 $`S_h`$ 上恰化为度数 1 的非退化乘性-加性混合特征和，故对 $`100\%`$ 的 $`\chi \in \mathcal{C}_{h+1}`$ 精确成立 $`\lvert\widehat{\mathbf{1}}_{S_h}(\chi)\rvert^2 = 3^h = Q`$（两组外陪集与 $`\mathcal{B}_0`$ 构成 $`\mathbb{C}^Q`$ 中精确互无偏基）；对一般外壳层 $`r = h + s`$（$`s \ge 1`$），函数域 Dirichlet 特征模 $`z^{h+s+1}`$ 的黎曼假设给出短区间上界

```math
\bigl\lvert \widehat{\mathbf{1}}_{S_h}(\chi) \bigr\rvert \;\le\; \binom{h + s - 1}{s - 1} 3^{h/2} \qquad \bigl(r(\chi) = h + s,\ s \ge 1\bigr).
\tag{14.4}
```

#### 14.2　无进位 $`u \leftrightarrow 3u`$ 保矩三次群、$`3 \mid r`$ 恒等消没与折叠零化子 Parseval

在特征 3 中，由于 $`\log'(1 + u) = u'/(1 + u) = 0`$ 当且仅当 $`u \in \mathbb{F}_3[z^3]`$，定义截断三次偏移子群

```math
U_r := \Bigl\{\sum_{\substack{3 \le 3j \le r}} u_{3j} z^{3j} : u_{3j} \in \mathbb{F}_3\Bigr\}, \qquad \lvert U_r \rvert = 3^{\lfloor r/3 \rfloor}.
\tag{14.5}
```

对任意 $`f \in G_r`$ 与一切 $`u \in U_r`$，反转乘积 $`f \cdot (1 + u) \bmod z^{r+1}`$ 保持全部 Newton 幂和矩 $`S_m`$ 逐点不变，故任意仅依赖矩 $`(S_1, \ldots, S_{2K-2})`$ 的核 $`\Phi_K`$（含 $`\Delta_K`$ 与 $`w_{J_K}\Delta_{J_K}`$）在 $`1 + U_r`$ 陪集上严格不变：

1. **二阶矩精确恒等式与 $`3 \mid r`$ 壳层全消没**：对导体为 $`r \ge 1`$ 的任意特征 $`\chi \in \mathcal{C}_r`$，三次轨道平均二阶矩满足

```math
M_2(\chi; U_r) := \mathbb{E}_{Y \in G_r}\Bigl\lvert \mathbb{E}_{u \in U_r} \chi(1 - Y u)\Bigr\rvert^2
= \begin{cases}
0, & 3 \mid r, \\
3^{-\lfloor r/3 \rfloor}, & 3 \nmid r.
\end{cases}
\tag{14.6}
```

   特别地，凡满足 $`3 \mid r`$（$`r \ge 3`$）的导体壳层上恒有 $`\widehat{\Phi}_K(\chi) \equiv 0`$；且由上三角双线性配对的辛核分解，对一切 $`3 \nmid r`$ 的特征成立紧有限上界 $`\mathbb{E}_{Y \in G_r}\lvert\mathbb{E}_{u \in U_r}\chi(1 - Y u)\rvert \le 3^{-(\lfloor r/3\rfloor + 1)/2}`$（在辛满秩特征上取等号，确立单特征 $`-r/6`$ 辛 Gauss 和屏障）。
2. **折叠零化子混合变换 Parseval 与 $`K < \frac{3}{5}h + 1`$ 主定理**：在非三倍矩空间 $`\mathbb{F}_3^{M_r}`$（$`M_r := r - \lfloor r/3\rfloor`$）上对混合核 $`\mathcal{K}_r(\chi, B) := \mathbb{E}_{P_0 \in G_r}[\chi(P_0) e_3(-B \cdot \mathbf{s}(P_0))]`$ 应用纤维正交分解，得精确恒等式

```math
\sum_{B \in \mathbb{F}_3^{M_r}} \lvert \mathcal{K}_r(\chi, B)\rvert^2 = M_2(\chi; U_r) = \mathbf{1}_{3 \nmid r}\, 3^{-\lfloor r/3 \rfloor}.
\tag{14.7}
```

   在折叠零化子对偶子空间（维数 $`\le \frac{1}{3}(2K - 2) + \frac{2}{3}r + O(1)`$）上施用 Cauchy–Schwarz 并配 §8.2 的二次 Gauss 和 RH 界，将 §8.3 的低导体惩罚从 $`+2r/3`$ 压低四倍至 $`+r/6`$，使最优切换点从 $`r_* = 2K/5`$ 直推至满深 $`r_* = K`$，得到一致谱界

```math
\max_{\substack{\chi \in \widehat{G}_L \\ r(\chi) = r}} \bigl\lvert \widehat{\Phi}_K(\chi) \bigr\rvert
\;\le\; \mathbf{1}_{r = 0 \lor 3 \nmid r} \cdot 3^{-\min(K, r)/6 + o(K)}.
\tag{14.8}
```

   将 `(14.3)` 与 `(14.8)` 代入分层算子范数分解 $`\lVert X^{(K)}\rVert_{\mathrm{op}} \le Q\bigl(\max_{r \le h}\lvert\widehat{\Phi}_K\rvert + \sum_{k=1}^c 2\cdot 3^{k-1}\max_{r=h+k}\lvert\widehat{\Phi}_K\rvert\bigr)`$ 并与物理空间 Frobenius 守恒 $`\lVert X^{(K)}\rVert_{\mathrm{F}}^2 \le Q^2`$ 插值（$`T_4(X^{(K)}) \le \lVert X^{(K)}\rVert_{\mathrm{op}}^2 \lVert X^{(K)}\rVert_{\mathrm{F}}^2`$），即证对一切 $`1 \le K < \frac{3}{5}h + 1`$：

```math
Q^{-4} T_4(\Delta_K),\; Q^{-4} T_4(w_{J_K}\Delta_{J_K})
\;\le\; 3^{-K/3 + o(h)} + \mathbf{1}_{t(K) > h}\, 3^{-\frac{1}{3}h + \frac{5}{3}(t(K) - h) + o(h)}.
\tag{14.9}
```

   当 $`K = \lfloor h/2\rfloor + 1`$ 时得半程幂省 $`Q^{-1/6 + o(1)}`$；令两项指数 $`-\frac{\kappa}{3} = -\frac{1}{3} + \frac{5}{3}(2\kappa - 1)`$ 平衡，解得唯一最优深度比 $`\kappa_* = \frac{6}{11}`$（$`K = \lfloor \frac{6}{11}h\rfloor`$），对应峰值幂省 **`Q^{-2/11 + o(1)}`**；令第二项指数小于零解得精确无条件幂省区间 $`2\kappa - 1 < \frac{1}{5} \iff \kappa < \frac{3}{5}`$。此外，将 $`t`$-进矩层（截断 Hankel 核）与 $`\infty`$-进短区间层（Hayes 外幂楔积核）置于函数域阿代尔环 $`\mathbb{A}_{\mathbb{F}_3(t)}`$ 上同步比较，确立**函数域同时阿代尔张量比较原理（`FF-SAC`）**。

#### 14.3　直接四重傅里叶 MUB 模展开的五类陪集分割与爆炸度数公式

设 $`K = \kappa h`$（$`\kappa > 1/2`$），外导体余量 $`c = \alpha h + O(1)`$（$`\alpha := 2\kappa - 1 > 0`$）。若放弃分层算子-Frobenius 插值，改为对四重特征展开

```math
Q^{-4} T_4\bigl(X^{(K)}\bigr)
= Q^{-4} \sum_{\chi_1, \chi_2, \chi_3, \chi_4 \in \widehat{G}_{h+c}}
\widehat{\Phi}_K(\chi_1)\overline{\widehat{\Phi}_K(\chi_2)}\,\overline{\widehat{\Phi}_K(\chi_3)}\widehat{\Phi}_K(\chi_4)\,
\widehat{\mathbf{1}}_{S_h}(\overline{\chi}_1\chi_3)\,\widehat{\mathbf{1}}_{S_h}(\chi_2\overline{\chi}_4)\,\widehat{\mathbf{1}}_{S_h}(\overline{\chi}_1\chi_2)\,\widehat{\mathbf{1}}_{S_h}(\chi_3\overline{\chi}_4)
\tag{14.10}
```

直接施用块正交 $`\widehat{\mathbf{1}}_{S_h}(\psi) = Q\mathbf{1}_{\psi = 1}`$（$`r(\psi) \le h`$）以及外壳层 MUB / Weil 模上界 `(14.4)`，写 $`\chi_j = \beta_j \theta_j`$（$`\beta_j \in \mathcal{B}_0,\ \theta_j \in \widehat{U}_{h, h+c}`$）与陪集谱向量 $`d_\theta(\beta) := \widehat{\Phi}_K(\beta\theta)`$。按四圈图 $`C_4 = \{(1,2), (2,4), (4,3), (3,1)\}`$ 上同陪集边数 $`e_{\mathrm{on}} \in \{4, 2, 1, 0\}`$ 精确划分为五类（记 $`B(s) := \binom{h+s-1}{s-1}`$，三进制熵 $`H_3(p) := -p\log_3 p - (1-p)\log_3(1-p)`$）：

| 陪集四圈类 / 4-Cycle Partition Class | 同陪集边数 $`e_{\mathrm{on}}`$ | 归一化精确上界表达式 / Normalized Bound Expression | 渐近三进制度数 $`\frac{1}{h}\log_3(\cdot)`$（$`c = \alpha h,\ \alpha = 2\kappa - 1 > 0`$） |
| --- | :---: | --- | --- |
| **I. 单陪集全对角**（$`\theta_1 = \theta_2 = \theta_3 = \theta_4`$） | `4` | $`\sum_\theta \lVert d_\theta\rVert_4^4 \le (\max_\theta \lVert d_\theta\rVert_\infty^2)\sum_\theta \lVert d_\theta\rVert_2^2`$ | $`-\frac{1}{3}\min(\kappa, 1) < 0`$（恒指数衰减） |
| **II. 对边成对匹配**（$`\theta_1 = \theta_2 \ne \theta_3 = \theta_4`$ 等） | `2`（平行对边） | $`2 Q^{-1} \sum_{\theta \ne \theta'} B(s_{\theta,\theta'})^2 \lVert d_\theta\rVert_2^2 \lVert d_{\theta'}\rVert_2^2`$ | $`-1 + 2(1 + \alpha) H_3\!\bigl(\frac{\alpha}{1+\alpha}\bigr)`$ |
| **III. $`3 + 1`$ 分割**（$`\theta_1 = \theta_2 = \theta_3 \ne \theta_4`$ 等） | `2`（相邻两边） | $`4 Q^{-1} \sum_{\theta \ne \theta'} B(s_{\theta,\theta'})^2 \lVert d_\theta\rVert_3^3 \lVert d_{\theta'}\rVert_1`$ | $`-\frac{2}{3} + \frac{1}{2}\alpha + 2(1 + \alpha) H_3\!\bigl(\frac{\alpha}{1+\alpha}\bigr)`$ |
| **IV. $`2 + 1 + 1`$ 分割**（恰一条同陪集边） | `1` | $`4 Q^{-3/2} \sum B_{13} B_{24} B_{34} \lVert d_{\theta_1}\rVert_2^2 \lVert d_{\theta_3}\rVert_1 \lVert d_{\theta_4}\rVert_1`$ | $`-\frac{1}{2} + \alpha + 3(1 + \alpha) H_3\!\bigl(\frac{\alpha}{1+\alpha}\bigr)`$ |
| **V. 四边全跨陪集**（含四异陪集与交替 $`\theta_1 = \theta_4 \ne \theta_2 = \theta_3`$） | `0` | $`Q^{-2} \sum B_{13} B_{24} B_{12} B_{34} \lVert d_{\theta_1}\rVert_1 \lVert d_{\theta_2}\rVert_1 \lVert d_{\theta_3}\rVert_1 \lVert d_{\theta_4}\rVert_1`$ | **$`+2\alpha + 4(1 + \alpha) H_3\!\bigl(\frac{\alpha}{1+\alpha}\bigr) > 0`$（恒发散）** |

**结构诊断与下一步精确路线**：
1. 在第 V 类四边全跨陪集项中，四个内层特征 $`(\beta_1, \beta_2, \beta_3, \beta_4) \in \mathcal{B}_0^4`$（共 $`Q^4`$ 项）完全解耦：即便在 $`c = 1`$ 的纯平坦 MUB 壳层（$`B(1) = 1`$，零二项式损耗），取逐元素绝对值也把四个算子范数为 `1` 的酉 MUB 转移矩阵 $`(U_{\theta,\theta'})_{\beta,\beta'} := Q^{-1}\widehat{\mathbf{1}}_{S_h}(\overline{\beta\theta}\beta'\theta')`$ 替换为四个算子范数为 $`Q^{1/2}`$ 的正矩阵，产生 $`(Q^{1/2})^4 = Q^2`$ 膨胀因子。由于全局 Parseval 约束 $`\sum_\theta \lVert d_\theta\rVert_2^2 \le 1`$ 与逐点界 $`\lVert d_\theta\rVert_\infty \le 3^{-h/6}`$ 允许的最大 $`L^1`$ 质量恰为 $`\sum_\theta \lVert d_\theta\rVert_1 \asymp (Q \cdot 3^c)^{1/2} = Q^{1/2} 3^{c/2}`$（逐点代换 $`Q\lVert d_\theta\rVert_\infty`$ 反而给出更差的 $`3^{+\frac{4}{3}h + \frac{10}{3}c}`$），第 V 类给出精确正指数 $`+2\alpha + 4(1+\alpha)H_3(\frac{\alpha}{1+\alpha}) > 0`$（甚至在常数余量 $`c = 1`$ 时已退化为 $`O(1)`$ 无幂省，有限检验中 $`(h, K, L) = (2, 3, 4)`$ 处第 V 类达 `41.57`，而分层紧框架界仅为 `0.4445`）。
2. 因此，直接四重 MUB 模展开**不仅不能越过 $`K = \frac{3}{5}h`$，反而在一切 $`\kappa > 1/2`$ 上严格劣于分层算子-Frobenius 插值 `(14.9)`**。要真正突破 $`K = \frac{3}{5}h`$，必须保留酉转移矩阵 $`U_{\theta,\theta'}`$ 的相位正交性，在 Gram 算子 $`(X_{\mathrm{hi}})^* X_{\mathrm{hi}} = Q^2 \sum_{\theta, \theta'} V_\theta D_\theta^* U_{\theta,\theta'} D_{\theta'} V_{\theta'}^*`$ 中证明跨陪集根号色散 $`\lVert \sum_{\theta \in \mathcal{S}_k} V_\theta D_\theta V_\theta^\top \rVert_{\mathrm{op}} \ll 3^{k(1/2 + \varepsilon)} Q \max_{\mathcal{C}_{h+k}}\lvert\widehat{\Phi}_K\rvert`$；一旦跨陪集根号消去成立，算子指数将从 $`-\frac{1}{6}h + \frac{5}{6}c`$ 改善至 $`-\frac{1}{6}h + \frac{1}{3}c`$，从而把无条件幂省推进至 **$`K < \frac{3}{4}h`$**。

#### 14.4　跨陪集相干两道 Type-A 壁垒、对边酉保持 HS 迹峰值 $`Q^{-11/60}`$ 与鞅尾差分前沿

对第 $`k`$ 层外壳 $`\mathcal{C}_{h+k}`$（本原陪集数 $`M_k = 2 \cdot 3^{k-1}`$），写 $`A_k := Q^{-1} X_{\mathrm{hi}, k} = \sum_{\theta \in \Theta_k} V_\theta D_\theta V_\theta^\top`$，跨陪集酉转移矩阵 $`U_{\theta,\theta'} := V_\theta^* V_{\theta'}`$，非对角 Gram 块 $`B_{\theta,\theta'} := D_\theta^* U_{\theta,\theta'} D_{\theta'}`$。精确分析与零浮点分圆检验（$`h \in \{2, 3, 4\}`$，含 $`Q = 81,\ M_3 = 18`$）揭示两道封死纯算子路线的精确 Type-A 壁垒与一项无条件刷新峰值的新四次矩界：

1. **Type-A 壁垒 I（稠密支集 Grassmann 子空间相交饱和）**：设水平集 $`S_i := \{\beta \in \mathcal{B}_0 : \lvert d_i(\beta)\rvert \ge \alpha_i\}`$（$`\alpha_i > 0`$）。只要 $`\lvert S_1\rvert + \lvert S_2\rvert > Q`$，由 Grassmann 维数公式 $`\dim_{\mathbb{C}}(E_1 \cap U(E_2)) \ge \lvert S_1\rvert + \lvert S_2\rvert - Q \ge 1`$，对**任意**酉矩阵 $`U \in \mathrm{U}(Q)`$（即便平坦 MUB）恒有 $`\lVert D_1^* U D_2\rVert_{\mathrm{op}} \ge \alpha_1 \alpha_2`$。在特征 3 外壳层（如 $`r = 4`$）上峰值支集密度达 $`\lvert S_\theta\rvert = \frac{2}{3}Q > \frac{1}{2}Q`$，从而锁死全部非对角 Gram 块 $`\lVert B_{\theta,\theta'}\rVert_{\mathrm{op}} = \lVert d_\theta\rVert_\infty \lVert d_{\theta'}\rVert_\infty`$，使成对 Cotlar–Stein 与块 Schur 衰减率恒为 `0`。
2. **Type-A 壁垒 II（Dirac 点质量跨陪集相干锁）**：对保留全部 $`V_\theta, U_{\theta,\theta'}`$ 精确酉相位但抹去 $`D_\theta`$ 内部符号的正模算子 $`A_{\lvert D\rvert} := \sum_{\theta \in \Theta_k} V_\theta \lvert D_\theta\rvert V_\theta^\top`$，在群单位元标准基 $`e_1 = \delta_1`$ 上因一切特征恒满足 $`\psi_\theta(1)\psi_\beta(1) = 1`$，有精确相干下界 $`\lVert A_{\lvert D\rvert}\rVert_{\mathrm{op}} \ge \langle e_1, A_{\lvert D\rvert} e_1\rangle = Q^{-1}\sum_{\theta,\beta}\lvert d_\theta(\beta)\rvert = \Theta(M_k \lVert d\rVert_\infty)`$（例如在 $`(h, K, k) = (4, 5, 3),\ M_3 = 18,\ Q = 81`$ 处正模下界达 `0.2353 / 0.3081`，严格高于根号基准 $`\sqrt{M_3}\lVert d\rVert_\infty = 0.1765 / 0.1960`$）；而真实 Hankel 核凭借精确鞅尾差分恒等式 $`(X_{\mathrm{hi},k})_{m,n} = \mathbb{E}_{u \in U_{h+k, L}}[\Phi_K(\iota(m)\iota(n)u)] - \mathbb{E}_{u \in U_{h+k-1, L}}[\Phi_K(\iota(m)\iota(n)u)] \in [-2, 2]`$ 彻底避开 Dirac 相干对齐，实测算子范数落于 `[0.0936, 0.1513]` / `[0.1212, 0.1936]`（严格低于 $`\sqrt{M_3}\lVert d\rVert_\infty`$，比分层三角界小 `4.95× / 4.30×`）。
3. **对边酉保持 HS 迹第四矩界与无条件全局峰值升级（$`Q^{-2/11} \to Q^{-11/60}`$）**：在四次矩迹 $`Q^{-4} T_4(X^{(K)}) = \operatorname{Tr}((A^* A)^2) = \sum_{\theta_1,\theta_2,\theta_3,\theta_4} \operatorname{Tr}(B_{\theta_1,\theta_2}\overline{U_{\theta_2,\theta_3}}B_{\theta_3,\theta_4}\overline{U_{\theta_4,\theta_1}})`$ 中，对每项施 Hilbert–Schmidt Cauchy–Schwarz 并利用 Frobenius 范数关于对边酉矩阵 $`\overline{U_{\theta_2,\theta_3}}, \overline{U_{\theta_4,\theta_1}}`$ 的双边酉不变性（免除两重 $`Q^{1/2}`$ 与两重二项式 Weil 损耗），对角项自动获得根号因子 $`\sqrt{M_k}`$，非对角项配 `(14.4)` 得无条件四次矩界

```math
Q^{-4} T_4\bigl(X^{(K)}\bigr)
\;\le\; \Biggl(\sum_{\theta_1, \theta_2 \in \Theta_{\le c}} \bigl\lVert B_{\theta_1, \theta_2}\bigr\rVert_{\mathrm{F}}\Biggr)^2
\;\le\; \Biggl(3^{-\frac{K}{6} + o(K)} + \sqrt{2}\sum_{k=1}^c 3^{-\frac{h}{6} + \frac{k}{3}} + \binom{h + c - 1}{c - 1} 3^{-\frac{h}{2} + c}\Biggr)^2.
\tag{14.11}
```

   在深度比 $`\kappa = \frac{11}{20} = 0.5500`$（$`c = \frac{1}{10}h + O(1)`$）处，由精确整数不等式 $`11^{132} < 3^{49}\cdot 10^{120}`$ 导出 $`-\frac{1}{2} + \frac{1}{10} + \frac{11}{10} H_3(\frac{1}{11}) < -\frac{11}{120}`$ 且对角外壳项 $`-\frac{1}{6} + \frac{1}{30} = -\frac{2}{15} < -\frac{11}{120}`$，从而**无条件将全局最强峰值幂省从 $`Q^{-2/11}`$（$`\approx Q^{-0.18182}`$）严格刷新至**

```math
Q^{-4} T_4\bigl(X^{(K)}\bigr) \;\le\; Q^{-\frac{11}{60} + o(1)} \qquad \Bigl(K = \Bigl\lfloor \frac{11}{20} h\Bigr\rfloor,\;\; \frac{11}{60} \approx 0.183333 > \frac{2}{11}\Bigr),
\tag{14.12}
```

   精确超越平衡点 $`\kappa_{**} \approx 0.550508`$ 处达 $`Q^{-0.18350 + o(1)}`$。进一步冲击 $`K < \frac{3}{4}h`$（条件峰值 $`Q^{-1/5}`$）的唯一算术前沿，即为在非对角块中利用特征 3 二次 Gauss 相位振荡证明 $`Q^{-1}\lVert X_{\mathrm{hi}, k}\rVert_{\mathrm{op}} \ll_\varepsilon 3^{k/2 + \varepsilon h}\max_{\mathcal{C}_{h+k}}\lvert\widehat{\Phi}_K\rvert`$。

### 15　定理 V 深化：无条件双侧素因子与中间导体全消、粗子单半群三片恒等式及条件 `FF-AL-Kuznetsov(θ=0)` 谱归约

在 §§11–12 建立的无条件双侧千分之一界 `[0.999049, 1.000951]` 基础上，本节记录残余凸四边形

```math
P_0 := \Bigl\{(s, u) \in \mathbb{Q}^2 : 0 \le u \le s \le \frac{1}{2},\; 3s - u \ge 1,\; 8s + 5u \le 6,\; 4u \ge 1 + s\Bigr\}, \qquad \operatorname{Area}(P_0) = \frac{71}{40480}
\tag{15.1}
```

（四顶点 $`V_1 = (5/11, 4/11),\ V_2 = (11/23, 10/23),\ V_3 = (1/2, 2/5),\ V_4 = (1/2, 3/8)`$）上的五项无条件结构推进，以及在明确标注谱假设 `FF-AL-Kuznetsov(θ=0)` 下的两项条件压缩与精确渐近归约。记 $`a := 1 - s,\ c := 1 - u,\ m := 1 - s - u \ge \frac{2}{23},\ \Delta := s - u \ge \frac{1}{23}`$。

#### 15.1　无条件进展：$`\mathcal{L}_6 \to \mathcal{L}_4`$ 剥离、Bagshaw Type-I 消去、素因子 $`A', C'`$ 全消、中间导体 $`d_0 \le mN`$ 全消与粗子单半群三片恒等式

1. **单标量归约与 $`\mathcal{L}_6 \to \mathcal{L}_4`$ 边界条带剥离（无条件）**：利用 `1+1` 方程 $`E A' + \lambda J C' = F`$ 在粗糙去平方测度下的精确 Buchstab 恒等式，从 `[0.999049, 1.000951]` 闭合至 `1 + o(1)` 完全等价于证明 $`(s, u) \in P_0`$ 上带号残余双线性差分为 $`o_*(1)`$。对任意边界退缩参数 $`\eta > 0`$，记内缩多边形 $`P_0^{(\eta)} := \{(s, u) \in P_0 : s \le \frac{1}{2} - \eta,\; 3s - u \ge 1 + 5\eta,\; 8s + 5u \le 6 - \eta,\; 4u \ge 1 + s + \eta\}`$。由水平 1 函数域 Linnik–Selberg 界（J. W. Cogdell & I. I. Piatetski-Shapiro, *The arithmetic and spectral analysis of Poincaré series*, Perspectives in Mathematics, vol. 13, Academic Press, 1990；参 N. T. Sardari & M. Zargar, *Ramanujan graphs and exponential sums over function fields*, *J. Number Theory* **217** (2020), 44–77, `arXiv:1909.07365`, Remark 3 after Conjecture 1.4，及 A. Florea, M. Lalín, A. Malik & A. Sahay, *The shifted convolution problem in function fields*, *Math. Ann.* **395** (2026), Art. 6, `arXiv:2502.16067`）给出的补集 $`P_0 \setminus P_0^{(\eta)}`$ 一致 $`O(\eta)`$ 上界，配合 $`L^1\text{-}L^2\text{-}L^4`$ Hölder 剥离与先 $`N \to \infty`$ 后 $`\eta \downarrow 0`$ 双极限，将原先依赖模 $`A'`$ 六次矩 $`\mathcal{L}_6`$ 的临界控制无条件降阶至四次色散矩 $`\mathcal{L}_4 < 3^{-(a' - u')N}`$（在 $`P_0^{(\eta)}`$ 内对角余量恒满足 $`2\Delta' - (a' - u') \ge \frac{3}{2}\eta > 0`$）。
2. **Bagshaw 互反能量 Type-I 消去与 $`k_0 \ge 3`$ 全局饱和（无条件）**：对 $`C' = X_C Y_C`$（$`\deg X_C = x_C N`$）的短因子切片，调用函数域倒数 Kloosterman 能量界（T. Bagshaw, *Bilinear forms with Kloosterman and Gauss sums in function fields*, *Finite Fields Appl.* **94** (2024), 102356, `arXiv:2304.05014`；*Bilinear Kloosterman sums in function fields and the distribution of irreducible polynomials*, *Canad. J. Math.* **78** (2026), no. 1, 302–327, `arXiv:2401.10399`），当 $`k_0 = 2`$ 时能量指数 $`E_{\mathrm{I}}(x_C; 2) := 4(x_C - \Delta) - \min(a, 2(2x_C - \Delta)) < -(a - u)`$ 无条件消去全部短切片

```math
x_C < \Delta + \frac{u}{4} = s - \frac{3}{4}u \qquad \Bigl(\text{以及高次互补区间 } x_C > 3m - \Delta,\ x_C < c - 4m\Bigr).
\tag{15.2}
```

   在锚点 $`(12/25, 39/100)`$ 处无条件消去至 $`x_C < 3/16 = 0.1875`$；同时严格证明 $`k_0 = 2`$ 在一切 $`k_0 \ge 2`$ 中唯一最优（阈值 $`\Delta + u/(2k_0)`$ 随 $`k_0`$ 严格递减），且跨模 $`2k_0`$ 阶 Hölder–Bagshaw 路线对一切 $`k_0 \ge 3`$ 在整个 $`P_0`$ 上遭遇全局天花板饱和 $`6m - a = 5 - 5s - 6u \ge 0`$（在 $`V_2 = (11/23, 10/23)`$ 取 `0`）。
3. **双侧陈氏二项 Möbius–Weil 双曲消去：彻底消灭全部不可约素因子 $`A', C'`$（无条件）**：经分块 Bonferroni 根基展开将互素条件化为固定根基对的模同余后，对任意截断阈值 $`y_A = x_A^{\min} N,\ y_C = x_C^{\min} N`$ 引入陈氏二项恒等式

```math
\mu(A') = -\bigl(\mu_{\le y_A} * \mu_{\le y_A} * 1\bigr)(A') + \bigl(\mu_{> y_A} * \mu_{> y_A} * 1\bigr)(A') + 2\mu_{\le y_A}(A').
\tag{15.3}
```

   因为 $`\deg A' = a' N \ge \frac{1}{2}N > 2y_A`$，末项 $`2\mu_{\le y_A}(A') \equiv 0`$。对第一项 $`A' = M_1 M_2 Z_A`$（$`\deg(M_1 M_2) \le 2y_A`$），固定单模 $`C' \in \mathcal{M}_{c' N}`$ 并对自由双曲变量 $`(E', Z_A)`$ 作模 $`C'`$ 加性完备化为单模 Kloosterman 和 $`\lvert S(L, K F \overline{M_1 M_2}; C')\rvert \le 2^{\omega(C')} \lvert C'\rvert^{1/2} \lvert\gcd(L, K, C')\rvert^{1/2}`$。求和后总误差阶为 $`O_\varepsilon\bigl(3^{(2\frac{y_A}{N} + \frac{3(1-u)}{2} + \varepsilon)N}\bigr)`$，其严格小于主尺度 $`3^N`$ 当且仅当

```math
2\frac{y_A}{N} + \frac{3(1 - u)}{2} < 1 \iff \frac{y_A}{N} < \frac{3u - 1}{4};
\qquad
\text{对称地对 } C'\text{ 侧：}\; 2\frac{y_C}{N} + \frac{3(1 - s)}{2} < 1 \iff \frac{y_C}{N} < \frac{3s - 1}{4}.
\tag{15.4}
```

   由于在全部 $`(s, u) \in P_0`$ 上恒有 $`\frac{3u - 1}{4} \in [\frac{1}{44}, \frac{7}{92}]`$（严格大于 `0`）且 $`\frac{3s - 1}{4} \in [\frac{1}{11}, \frac{1}{8}]`$，第二项卷积 $`(\mu_{> y} * \mu_{> y} * 1)(F)`$ 在**所有不可约素多项式 $`A' \in \mathcal{P}_{a' N}`$ 与 $`C' \in \mathcal{P}_{c' N}`$ 上恒等于 `0`**，无条件将两侧存活平衡 Type-II 区间压缩至

```math
x_A \in \left[\frac{3u - 1}{4},\; \frac{1 - s}{2}\right], \qquad
x_C \in \left[\max\!\left(1 - u - 4m,\; \frac{3s - 1}{4}\right),\; \min\!\left(\frac{1 - u}{2},\; 3m - \Delta\right)\right].
\tag{15.5}
```

4. **首一同余纤维正交与 $`P_0`$ 全域中间导体 $`d_0 \le (1 - s - u)N`$ 全消（无条件）**：在无目标四次色散矩 $`\mathcal{L}_4(b, D)`$ 的模 $`B = B_0 B_1`$ Dirichlet 特征展开中，设本原导体为 $`B_0 \in \mathcal{M}_{d_0 N}`$（$`0 < d_0 \le m = 1 - s - u`$），记无权光滑特征和 $`E_k(\chi) := \sum_{F \in \mathcal{M}_k} \chi(F)`$。由首一多项式带余除法 $`F = Q B_0 + R`$ 的精确同余纤维计数：
   - 当 $`k \ge \deg B_0`$ 时，商映射 $`Q \in \mathcal{M}_{k - \deg B_0} \mapsto Q B_0 + R \in \mathcal{M}_k`$ 在每个余数类 $`R \bmod B_0`$ 上给出大小恒为 $`3^{k - \deg B_0}`$ 的均匀纤维，故对一切非主本原特征 $`\chi^* \bmod B_0`$ **精确恒有 $`E_k(\chi^*) = 0`$**；
   - 当 $`0 \le k < \deg B_0`$ 时，余数映射 $`F \mapsto F \bmod B_0`$ 在 $`\mathcal{M}_k`$ 上严格单射（每类纤维数 $`N_k(u) \in \{0, 1\}`$），由特征正交性得精确无因子膨胀 Parseval 上界 $`\sum_{\chi \bmod B_0} \lvert E_k(\chi)\rvert^2 \le \varphi(B_0) 3^k < 3^{2\deg B_0}`$。

   结合素分解切片上的函数域 Weil 黎曼假设 $`\lvert M_x(\chi^*)\rvert \le N^{O(1)} 3^{xN/2}`$（以及逐点除数系数天花板 $`12^{10} < 3^{23} \implies \log_3(2\sqrt{3}) < \frac{23}{20}`$），本原导体层 $`d_0`$ 对 $`\mathcal{L}_4`$ 的贡献指数满足

```math
E_{\mathcal{L}_4}(x; d_0) := -3a - 4\Delta + 2x + 5d_0 \;\le\; -2a - 3\Delta + 5m = -m + (4 - 7s - 3u) \;\le\; -m - \frac{3}{11}
\tag{15.6}
```

   （同时块筛辅助模层满足 $`d_0 - \frac{1-s}{2} \le -\frac{1}{11}`$），在整个 $`P_0`$ 上以统一严格负裕度 $`\le -3/11`$ **无条件彻底消灭全部中间导体 $`0 < d_0 \le (1 - s - u)N`$**（在锚点 $`(12/25, 39/100)`$ 处指数达 $`-33/50 < -13/100`$，消去范围直推至 $`d_0 < \frac{59}{250}N = 0.236N`$）。
5. **粗子单半群三片 Möbius 恒等式、重数加权素因子解耦与部分 Atkin–Lehner 代数（无条件）**：
   - **粗子单半群三片恒等式**：对任意完全乘性粗性谓词 $`\mathbf{1}_{\mathcal{R}}`$（如 $`P^-(F) > y := \lfloor \kappa N\rfloor`$）与加性次数函数 $`\deg`$，记 $`\mu_{\mathcal{R}} := \mu \cdot \mathbf{1}_{\mathcal{R}}`$。只要 $`y_A < \deg A'`$，在粗子单半群 $`\mathcal{R}`$ 内部对任意分割阈值 $`k_{\mathrm{cut}}`$ 恒有逐点精确恒等式

```math
\mu_{\mathcal{R}}(A')
= -\bigl(\mu_{\mathcal{R}, \le y_A} * \mu_{\mathcal{R}, \le y_A} * \mathbf{1}_{\mathcal{R}}\bigr)(A')
  + \sum_{\substack{D_1 D_2 D_3 = A' \\ \deg D_1 > y_A,\, \deg D_2 > y_A \\ k_x(D_1, A') \le k_{\mathrm{cut}}}} \mu_{\mathcal{R}}(D_1)\mu_{\mathcal{R}}(D_2)\mathbf{1}_{\mathcal{R}}(D_3)
  + \sum_{\substack{D_1 D_2 D_3 = A' \\ \deg D_1 > y_A,\, \deg D_2 > y_A \\ k_x(D_1, A') > k_{\mathrm{cut}}}} \mu_{\mathcal{R}}(D_1)\mu_{\mathcal{R}}(D_2)\mathbf{1}_{\mathcal{R}}(D_3),
\tag{15.7}
```

     其中主短因子次数 $`k_x(D_1, A') := \min\bigl(\deg D_1,\, \deg A' - \deg D_1\bigr)`$（当 $`\deg D_1 \le \frac{1}{2}\deg A'`$ 时取 $`X_A := D_1,\ Y_A := D_2 D_3`$；当 $`\deg D_1 > \frac{1}{2}\deg A'`$ 时取 $`X_A := D_2 D_3,\ Y_A := D_1`$）恒严格落入压缩半程区间 $`(y_A,\, \lfloor \frac{1}{2}\deg A'\rfloor]`$。
   - **重数加权素因子解耦恒等式**：对任意无平方首一多项式 $`X_A`$ 与正整数次数 $`v`$，避免任何破坏模式权对称性的字典序破平，按下式提取最小次数素因子 $`E \in \mathcal{P}_v`$：

```math
\mathbf{1}_{\min_{\pi \mid X_A} \deg\pi = v}
= \sum_{\substack{E \in \mathcal{P}_v \\ E \mid X_A}} \frac{\mathbf{1}_{P^-(X_A / E) \ge v}}{1 + \#\{\pi \mid (X_A / E) : \deg\pi = v\}}.
\tag{15.8}
```

     式 `(15.8)` 右端余因子权 $`w_v(X_A') := (1 + \#\{\pi \mid X_A' : \deg\pi = v\})^{-1} \in (0, 1]`$ 仅依赖 $`X_A' := X_A / E`$ 的素因子次数多重集，在互素集 $`E \nmid X_A'`$ 上与所提取的具体素式 $`E \in \mathcal{P}_v`$ **完全独立**。
   - **部分 Atkin–Lehner 双陪集互反与 Hecke–Poincaré Iwasawa 递推**：在混合同余子群 $`\Gamma_0(r s)`$（$`\gcd(r, s) = 1,\ u_0 r + v_0 s = 1`$）上，部分 Atkin–Lehner 算子 $`W_r`$ 的下排参数化 $`C = Z - v_0\delta,\ D = sZ + u_0 r\delta`$ 建立互素双射 $`\gcd(C r s, D) = 1 \iff \gcd(Z, r) = 1 \land \gcd(\delta, sZ) = 1`$ 与 Bruhat 互反恒等式 $`(A u_0 + B v_0 s)\delta r + (A - B r)(sZ) = 1`$；在 $`\Gamma_0(L)`$ 的 Iwasawa 极限圆坐标上，最小右 $`\mathrm{PGL}_2(\mathcal{O}_\infty)`$-不变高度 $`A_M := \deg M + 2`$ 的 Poincaré 级数对一切 $`\pi \nmid L`$ 满足精确递推 $`T_\pi P_{M, \deg M+2} = P_{M\pi, \deg(M\pi)+2} + \mathbf{1}_{\pi \mid M} 3^{\deg\pi} P_{M/\pi, \deg(M/\pi)+2}`$（当 $`\pi \mid L`$ 时 $`U_\pi P_{M, \deg M+2} = P_{M\pi, \deg(M\pi)+2}`$），且树邻接 Chebyshev 移位满足 $`F_{b, k_n+2+\delta} = 3^{\delta/2} U_\delta(T_\infty/(2\sqrt{3})) F_{b, k_n+2}`$（$`\delta \ge 0`$，$`\lvert U_\delta(x)\rvert \le \delta + 1`$ 于 $`[-1, 1]`$）。

#### 15.2　条件于 `FF-AL-Kuznetsov(θ=0)`（第一级）：单次四定向色散与 `< 74 ppm` 凸三角形压缩

**显式谱假设 `FF-AL-Kuznetsov(θ=0)`**：在 $`\mathrm{PGL}_2(\mathbb{F}_3(t))`$ 的无平方同余子群 $`\Gamma_0(r)`$（$`r \in \mathcal{M}_{d_r N}`$ 无平方因子）上，对尖点对 $`(\infty, 0)`$ 的首一模 Kloosterman 双线性型（其中首一顶位超度量不变性与 Hecke–Atkin–Lehner 对合交换性将长目标 $`\deg F = N`$ 解耦为酉特征值因子 $`\lvert\lambda_j(F_{\mathrm{cop}})\rvert \le \tau(F_{\mathrm{cop}}) = 3^{o(N)}`$），假设函数域 Kuznetsov 迹公式在 Ramanujan–Petersson 谱界 $`\theta = 0`$（Drinfeld–Lafforgue）下给出双线性大筛算子范数上界

```math
\left\lvert \sum_{\substack{Z \in \mathcal{M}_{d_N N} \\ (Z, r) = 1}} \frac{1}{\lvert Z\rvert}
\sum_{\deg m' < d_m N} \sum_{\deg n' < d_n N} a_{m'} b_{n'} S\bigl(-m'\overline{r}_Z,\, n';\, Z\bigr)\right\rvert
\;\ll_\varepsilon\; 3^{(\frac{d_r}{2} + \varepsilon)N}
\bigl(1 + 3^{\frac{d_m - d_r}{2}N}\bigr)\lVert a\rVert_2
\bigl(1 + 3^{\frac{d_n - d_r}{2}N}\bigr)\lVert b\rVert_2.
\tag{15.9}
```

当单次 Cauchy–Schwarz 外置因子次数满足 $`d_{\mathrm{out}} < d_M`$（$`d_N = 1 - d_M,\ d_r = 2d_{\mathrm{in}}`$）时，式 `(15.9)` 给出的平方总三进制度数上界为 $`\max\bigl(1 + d_{\mathrm{out}} + d_N,\; 2 + 2m - d_N,\; E_{\mathrm{spec}}\bigr)`$，其中

```math
E_{\mathrm{spec}}(d_N, d_{\mathrm{out}}, d_{\mathrm{in}}, m)
:= 1 + 2d_{\mathrm{in}} + \frac{1}{2}d_{\mathrm{out}} + \frac{1}{2}d_N
+ \max(0, m - d_{\mathrm{in}}) + \frac{1}{2}\max(0, d_N - d_{\mathrm{out}} - 2d_{\mathrm{in}}).
\tag{15.10}
```

**条件定理 A（单次四定向 `42.83%` 面积切除与 `< 74 ppm` 窗口）**：在假设 `FF-AL-Kuznetsov(θ=0)` 下，对压缩窗口 `(15.5)` 中每个二因子对 $`(x_A, x_C)`$ 同时联立全部四种单色散定向 $`(A'\text{-外 } Y_A,\ A'\text{-外 } X_A,\ C'\text{-外 } Y_C,\ C'\text{-外 } X_C)`$：
1. 四定向极小值严格小于 `2` 覆盖 $`(s, u) \in P_0`$ 当且仅当 $`5s + 4u > 4`$（四线 $`3s - u = 1,\ 2s + 5u = 3,\ 13s + 7u = 9,\ 5s + 4u = 4`$ 共交于 $`W_2 = (\frac{8}{17}, \frac{7}{17})`$，在 $`P_0`$ 上 $`5s + 4u > 4 \implies 13s + 7u > 9`$），精确切除 $`P_0`$ 顶部凸四边形 $`V_2 W_2 V_4 V_3`$（面积占比 **`517 / 1207 ≈ 42.8335%`**，含 $`V_4 = (1/2, 3/8)`$ 以上的整段右边界 $`s = 1/2`$），留存残余区域坍缩为凸三角形

```math
\widetilde{P}_0^{\mathrm{AL}} := \bigl\{(s, u) \in P_0 : 5s + 4u \le 4\bigr\} = \triangle V_1 V_4 W_2, \qquad
\operatorname{Area}\bigl(\widetilde{P}_0^{\mathrm{AL}}\bigr) = \frac{3}{2992}.
\tag{15.11}
```

2. 在 $`\widetilde{P}_0^{\mathrm{AL}}`$ 内部，单次四定向色散与固定水平多尖点混合色散均存在算术障碍：在点 $`(s, u) = (\frac{99}{200}, \frac{19}{50}) \in \widetilde{P}_0^{\mathrm{AL}}`$ 取二素乘积见证 $`(x_A, x_C) = (\frac{1}{20}, \frac{61}{500})`$，四路单色散指数为 $`(\frac{83}{40}, \frac{449}{200}, \frac{2003}{1000}, \frac{4619}{2000}) > 2`$；在锚点 $`(\frac{12}{25}, \frac{39}{100})`$ 取见证 $`(x_A, x_C) = (\frac{1}{10}, \frac{3}{10})`$ 时，固定水平 $`\Gamma_0(X_{A,1}X_{A,2}X_{C,1}X_{C,2})`$ 双侧混合色散指数为 $`\frac{433}{200} > \frac{403}{200} > 2`$。
3. 将切除条件 $`5a + 4l > 4 \cdot 10^6`$ 代入 §12.3 的 77,688 格纯整数向外取整求积并完整计入底部两行 $`l \in \{374{,}990, 375{,}000\}`$ 与 $`V_4 = (1/2, 3/8)`$ 相接处的 §12.4 光滑 $`C^2`$ 样条尾项 $`2 \times 1{,}375 / 10^9`$，在最优中心 $`c_B = \frac{38{,}421}{100{,}000}`$ 处将双侧总相对误差压缩 **`12.9×`** 至

```math
2 \cdot \left(\frac{35{,}457}{10^9} + \frac{1{,}375}{10^9}\right) \;\le\; \frac{73{,}662}{10^9} \;<\; \frac{74}{10^6},
\tag{15.12}
```

   对应条件双侧渐近窗口 **`[0.999926, 1.000074]`**。

#### 15.3　条件于 `FF-AL-Kuznetsov(θ=0)`（第二级）：粗子单半群三片合成闭合精确 `1 + o(1)` 与无穷远分歧谱阈值

若不在分块光滑筛之后强行拼接 `(11.1)`（那样会触发 Buchstab 粗糙指示函数的反号重生），而是在 §12.1 留存区域 $`R_{\mathrm{mid}} := [0.453, 0.5] \times [0.37499, 0.437)`$（已由 §11.1 与 §12.1 第 1 步无条件覆盖其补集）中，**先在 $`y`$-粗子单半群 $`\mathcal{R}_y`$（$`y = \lfloor \kappa N\rfloor`$）内部对 $`Z_A^{c_A(I)}(X)`$ 的余因子权 $`\mu_{\mathcal{R}_y}(A')`$ 直接施用三片恒等式 `(15.7)`**，再按各片结构分别展开，可完全避开 Buchstab 反号重生并将整个 `1 + o(1)` 归约为纯水平谱假设 `FF-AL-Kuznetsov(θ=0)`：

**条件定理 B（`FF-AL-Kuznetsov(θ=0)` $`\implies`$ 固定 $`\mathbb{F}_3[t]`$ 等次数 `1+1` 与孪生素式精确 `1 + o(1)`）**：在假设 `FF-AL-Kuznetsov(θ=0)` `(15.9)` 下，对任意 $`\lambda \in \{\pm 1\}`$ 与一致允许目标 $`F \in \mathcal{F}_{N, \lambda}`$，有

```math
\lim_{N \to \infty}\ \sup_{\substack{\lambda = \pm 1 \\ F \in \mathcal{F}_{N,\lambda}}}
\left\lvert \frac{N^2 G_\lambda(F)}{3^N \mathfrak{S}_3(F)} - 1 \right\rvert = 0.
\tag{15.13}
```

*归约证明骨架（双极限 $`N \to \infty`$ 先行、$`\kappa \downarrow 0`$ 后行）*：固定绝对裕度常数 $`\delta_1 := \frac{1}{500} = 0.002`$ 与固定线性筛截断比 $`\tau := \frac{1}{5000} = 0.0002 \ll \delta_1`$。在 $`(s, u) \in R_{\mathrm{mid}}`$ 上取粗子单半群三片分解参数

```math
\frac{y_A}{N} := \frac{3u - 1}{4} - \delta_1 \;\ge\; \frac{11{,}697}{400{,}000} > 0.0292, \qquad
\frac{k_{\mathrm{cut}}}{N} := \max\!\left(\frac{y_A}{N},\; 1 - s - u + 2\delta_1\right) < \frac{1 - s}{2}.
\tag{15.14}
```

对任意满足 $`0 < \kappa < \min(\tau, 10^{-3})`$ 的粗度参数 $`y = \lfloor \kappa N\rfloor`$，任何 $`y`$-粗多项式 $`H \in \mathcal{R}_y`$（$`\deg H \le N`$）至多含 $`\Omega(H) < 1/\kappa`$ 个素因子，故 `(15.7)` 三片的逐点模式权绝对值一致有界于仅依赖 $`\kappa`$ 的常数 $`3^{1/\kappa}`$；同时一切含平方素因子 $`p^2 \mid H`$（$`\deg p > \kappa N`$）的非无平方粗项在经验测度与参考测度中的 $`L^1`$ 总质量均为 $`O_\kappa(3^{-\kappa N}) = o_N(1)`$。在 $`\mathcal{D}(Z_A^{c_A(I)}, Z_I^{c_B})`$ 中将 `(15.7)` 拆为三片：
1. **第一片（短双因子片 $`\deg D_1, \deg D_2 \le y_A`$，无条件闭合）**：在 $`X = E' D_1 D_2 D_3`$ 与 $`Y = J C'`$ 中，$`E'`$、$`D_3`$ 与 $`J`$ 上的粗无平方权 $`\mathbf{1}_{\mu^2 = 1, P^- > \kappa N}`$ 经筛水平为 $`\tau N`$ 的线性筛基本引理权 $`\theta_{\mathrm{FL}}^\pm`$ 展开为短除数 $`T_E \mid E',\ T_3 \mid D_3,\ T_J \mid J`$（度数均 $`\le \tau N`$，配合小平方筛因子消去 $`(\kappa N, \tau N]`$ 平方）。筛余误差与模式权上界 $`3^{1/\kappa}`$ 之积满足 $`3^{1/\kappa} \kappa^{-O(1)} \exp(-(\tau/\kappa)\log(\tau/\kappa)) \to 0`$（当 $`\kappa \downarrow 0`$ 时超指数衰减）。固定短筛因子并约去 $`\gcd \mid F`$ 后，自由双曲对 $`(E'', Z_A)`$ 模单模 $`\widetilde{C} = T_J C'`$ 的零频主项与连续参考测度 $`\Lambda \otimes \Lambda`$ 抵消（且本身由 $`C'`$ 上的 $`\mu_{\mathcal{R}_y}(C')`$ Buchstab 衰减压至 $`3^{1/\kappa}\exp(-\frac{0.563}{\kappa}\log\frac{1}{\kappa}) \to 0`$），非零频单模 Kloosterman–Weil 平方指数在全部 `77,937` 格（含半次条带 $`s \in [0.499998, 0.5]`$）上严格满足 $`4\frac{y_A}{N} + 3(1 - u) + 4\tau \le \frac{249}{125} + \frac{4}{5000} = \frac{2491}{1250} < 2`$。
2. **第二片低段（$`y_A < k_x \le k_{\mathrm{cut}}`$，无条件由 `(11.1)` 闭合）**：保留无平方约束 $`\mu^2(X) = 1`$（误差 $`O_\kappa(3^{-\kappa N})`$），对主短因子 $`X_A`$（$`\deg X_A = k_x \in (y_A, k_{\mathrm{cut}}]`$）施用重数加权素因子提取恒等式 `(15.8)`，抽出最小次数素因子 $`E \in \mathcal{P}_v`$（$`\kappa N < v \le k_{\mathrm{cut}}`$）。此时余因子 $`A_{\mathrm{rem}} = E' Y_A (X_A / E)`$ 上的合成权重完全由素因子次数多重集决定、一致有界于 $`4^{1/\kappa} = O_\kappa(1)`$，且在 $`E \nmid A_{\mathrm{rem}}`$ 上与 $`E \in \mathcal{P}_v`$ 严格独立，而 $`Y`$ 端恰保持 §12 原生带号标记权 $`Z_I^{c_B}(Y)`$（对应 $`\ell = 0`$）。在全部 `77,937` 格四角点上恒有 $`\frac{v}{N} \le \frac{k_{\mathrm{cut}}}{N} \le u`$、$`\frac{v}{N} > \kappa`$ 及

```math
\frac{v}{N} + 2u \;\le\; (1 - s - u + 2\delta_1) + 2u = 1 - (s - u) + 2\delta_1 \;\le\; \frac{247}{250} = 0.988 < 1
\tag{15.15}
```

   （格盒跨角上界亦满足 $`\le \frac{3953}{4000} < 1`$），满足平方前固定公共因子引理 `(11.1)`（$`\ell = 0`$）的全部前提，故对每个固定 $`\kappa > 0`$ 当 $`N \to \infty`$ 时该片对 $`\mathcal{D}`$ 的贡献恒为 $`o_N(1)`$。
3. **第二片高段（$`k_{\mathrm{cut}} < k_x \le \lfloor \frac{1-s}{2}N\rfloor`$，条件于 `FF-AL-Kuznetsov(θ=0)` 闭合）**：同样以筛度 $`\tau = \frac{1}{5000}`$ 的线性筛基本引理将 $`E' = T_E E''`$ 与 $`J = T_J J''`$ 还原为自由首一多项式 $`E'', J''`$。固定短筛对 $`(T_E, T_J)`$（约去公因子后），将外因子 $`\widetilde{Y}_A := T_E Y_A`$（次数 $`((1-s) - x_A + d_{T_E})N`$）与模因子 $`\widetilde{C} := T_J C'`$（次数 $`(1 - u + d_{T_J})N`$）置于 Cauchy–Schwarz 之外，内层对无平方短因子 $`X_A`$（次数 $`x_A N > (1 - s - u + 2\delta_1)N`$）在精确减去模 $`\widetilde{Y}_A X_A`$ 的 $`H = 0`$ 零频主项 $`3^{\deg J''}/\lvert \widetilde{Y}_A X_A\rvert`$ 后作单次色散。由于两条同余合并在最小公倍模上，有效同余水平 $`r_G := \operatorname{lcm}(X_{A,1}, X_{A,2})`$ **恒为纯无平方水平**（无需混合水平部分 Atkin–Lehner），且外置 Cauchy–Schwarz 自动将 $`\widetilde{Y}_A, \widetilde{C}`$ 扩展为全体首一光滑求和。在全部 `77,937` 格（含 $`s = 1/2`$ 边界）的全部四角点与分段线性折点 $`x_A = s - u`$ 上，因为 $`x_A \ge 1 - s - u + \frac{1}{250}`$ 迫使 $`d_{\mathrm{out}} \le u - \frac{1}{250} + \tau < u`$ 且 $`\max(0, m - x_A) = 0`$，式 `(15.10)` 的纯水平谱指数严格满足

```math
\max_{R_{\mathrm{mid}}}\, \max_{x_A \in [k_{\mathrm{cut}}/N,\, (1-s)/2]}
E_{\mathrm{AL}}^{\mathrm{tot}}\bigl(1 - u, (1 - s) - x_A, x_A, m\bigr) + 4\tau
= \frac{399{,}251}{200{,}000} + \frac{4}{5000} = \frac{399{,}411}{200{,}000} = 1.997055 < 2.
\tag{15.16}
```

   先令 $`N \to \infty`$ 再令 $`\kappa \downarrow 0`$，三片之和在 `FF-AL-Kuznetsov(θ=0)` 下一致为 $`o_*(1)`$，证毕 `(15.13)`。

**球面 Bruhat–Tits 树右不变性阈值与 `FF-AL-Kuznetsov(θ=0)` 的精确局部表示论开口**：为何不能仅用无穷远球面 Bruhat–Tits 树 $`\mathcal{T}_\infty = \mathrm{PGL}_2(\mathbb{F}_3((t^{-1}))) / \mathrm{PGL}_2(\mathbb{F}_3[[t^{-1}]] )`$ 上的极限圆 Poincaré 级数内积 $`\langle F_{b, A_n^*}, W_r F_{a, A_m^*}\rangle`$ 直接无条件导出 `(15.9)`？精确局部核算揭示两条非阿基米德结构边界：
1. **右 $`\mathrm{PGL}_2(\mathcal{O}_\infty)`$-不变性下限与顶频超尖点穿透**：极限圆特征核 $`f_{a, A_m^*}(v(B, x)) = \mathbf{1}_{B = A_m^*}\psi_\infty(-m x)`$ 在树顶点集 $`\mathcal{T}_\infty`$ 上良定义（右 $`\mathrm{PGL}_2(\mathcal{O}_\infty)`$-不变）当且仅当 $`A_m^* \ge k_m + 2`$ 且 $`A_n^* \ge k_n + 2`$（其中 $`k_m = \deg m,\ k_n = \deg n`$）。然而 $`\sigma = 0`$ 轨道高度匹配强制 $`A_m^* + A_n^* = 2d_z + d_r`$，故球面树内积仅在模次数满足

```math
2d_z + d_r \;\ge\; k_m + k_n + 4
\tag{15.17}
```

   时存在。在 `1+1` 色散和的顶频临界区（Bessel 参数 $`\Xi = \lvert M_*\rvert\lvert K\rvert / (\lvert Z\rvert^2 \lvert r\rvert) = 3^{-2}`$），最高频对恰好位于 $`2d_z + d_r = k_m^{\max} + k_n^{\max} + 2 < k_m^{\max} + k_n^{\max} + 4`$，且对低模伸缩项 $`j < d_z`$ 更远低于 `(15.17)`——这正是 $`\mathrm{PGL}_2(\mathbb{F}_3((t^{-1})))`$ 的无穷远分歧主系列与超尖点自守表示进入 Kuznetsov 谱分解（不可被右 $`\mathrm{PGL}_2(\mathcal{O}_\infty)`$-球面树函数检测）的精确阈值。
2. **紧边界 $`A_n^* = k_n + 2`$ 处的首一共振**：即便在满足等号 $`2d_z + d_r = k_m + k_n + 4`$（$`A_m^* = k_m + 2,\ A_n^* = k_n + 2`$）的紧球面边界上，局部轨道和 $`\mathcal{J}_\sigma`$ 在 $`\sigma = 2`$ 处因 $`\mathbb{F}_3^\times`$ 中恒有 $`u_0^{-2} \equiv +1 \pmod 3`$，使末位相位系数化为 $`(\operatorname{lc}(m) - \operatorname{lc}(n))`$，在**一切首一频率对 $`(m, n)`$ 上恒为零**从而产生非零共振 $`\mathcal{J}_2 \neq 0`$（例如 $`r = t^2 + 1,\ m = t + 2,\ n = t + 1,\ d_z = 2`$ 时 $`\sigma = 2`$ 轨道和为 $`+6 \neq 0`$，总轨道内积为 $`+1 \neq -5 = \mathcal{K}(2) - \mathcal{K}(1)`$），且自内积 $`\lVert P_{n, k_n+2}\rVert_2^2`$ 经非线性 Möbius 映射 $`x' = \frac{a}{c} - \frac{1}{c^2\tilde{x}}`$ 耦合非对角 Kloosterman 和。因此，无条件证明 `(15.9)` 的精确下一步是在阿代尔函数域 Kuznetsov 迹公式中构造覆盖 $`\Xi \le 3^{-2}`$ 分歧区的非球面局部测试核（推广 Cogdell–Piatetski-Shapiro 1990 水平 1 迹公式至无平方水平 $`\Gamma_0(r)`$ 尖点对 $`(\infty, 0)`$）。

### 16　截至 `2026-12-16` 的同期文献补充归属（Changlong Du `2612.02006v1` 与特征 3 维数鸿沟）

1. **特征二全素数幂孪生与相邻次 Goldbach**：Changlong Du 在 `hexagon:2612.02006v1`（`2026-12-14`，承接其 `hexagon:2612.01386v1` 的 $`q = 2`$ 移位 Chowla）中证明了**全体偶素数幂 $`q = 2^a \ge 2`$ 上的多项式孪生素数与相邻次数 $`(n, n-1)`$ 二元 Goldbach 渐近公式**。与本稿第二部分（定理 II）的边界关系如下：定理 II 独立覆盖 $`q = 2^a \ge 2^{12}`$ 的**同次首系数 Goldbach 表述 `G2–G3`**、任意特征迹切片引理 2、二次纤维对数 Betti 引理 1 以及固定 $`q = 2`$ 同次 `G1` 的例外集幂省上界 $`O(n^3 2^{n/2})`$；特征二小域 $`q \le 2^{11}`$ 的孪生与相邻次 `G4` 渐近归功于 Du `2612.02006v1`。
2. **为何特征二机制不能直接跨入特征三闭合 $`P_0`$ 或推高 $`T_4`$**：在特征 2 中，Frobenius 平方线性化 $`(A + B)^2 = A^2 + B^2`$ 保留 $`1/2`$ 密度的偶指标自由度，足以在全体 $`q = 2^a \ge 2`$ 上闭合两点 Chowla 与双线性色散；而在特征 3 中，Frobenius 立方线性化 $`(A + B)^3 = A^3 + B^3`$ 仅保留 $`1/3`$ 密度的三倍指标群 $`1 + U_r`$，产生 $`1/2 - 1/3 = 1/6`$ 的固有自由度缺口——在定理 III 中体现为单特征辛 Gauss 和的精确饱和下界 $`3^{-r/6}`$，在定理 IV 中体现为 $`18(d + e) < n`$ 的宏观双除数斜率，在定理 V 中则体现为 $`s \in [5/11, 1/2]`$ 处非空的残余多边形 $`P_0`$。

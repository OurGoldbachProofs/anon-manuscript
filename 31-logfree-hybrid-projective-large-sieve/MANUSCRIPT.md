# A log-free hybrid large sieve for rational numbers

[Manuscript](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Exact verifier](verify_paper_bundle.py) · [Verification log](verify_paper_bundle.log)

## Results and normalisation

The main application is the squared operator norm in [Young, Theorem 1.1, equations (1.3) and (1.6)](https://arxiv.org/pdf/2208.03358v2#page=2). Characters are primitive at the varying modulus and unrestricted at the fixed positive integer modulus \(K\). Inputs are ordered coprime pairs with \(N/2<mn\le N\). For \(Q,N,T\ge1\) and any interval \(I\) of length at most \(2T\), Theorem 2 gives
\[
 \Delta_I\ll\varphi(K)(Q^2T+N/K).
\]
The constant is absolute. Relative to Young's estimate this removes \((QKTN)^\varepsilon\) and gains \(\varphi(K)/K\). Equation numbers refer to the version linked above.

* **Theorem 1** treats arbitrary complex coefficients on distinct reduced fractions \(t/a\), with \(A\le a<2A\) and unrestricted integer numerators. The projective form dominates the additive and primitive character forms. Its bound per unit energy is \(O(R+A^2/(Rb))\) for every \(b>0\). Continuous and dyadic subtractions give two choices of weight for the same proof. After inversion the density stays positive, while the diagonal becomes summable. A relative derivative estimate controls changes in both denominator coordinates by the norm of the entire positive form.
* **Theorem 2** uses character orthogonality at \(K\), then localisation in \(\log(m/n)\). The projection comparison precedes the change \(m\mapsto(m-cn)/K\). This order retains the zeros on nonunits. The integral over window centres counts each surviving input with mass \(1/T\).
* **Theorem 3** uses \(I=[T/2,T]\), \(L:=N/K\), and \(\mathcal R:=\Delta_I/(\varphi(K)(Q^2T+L))\). At \(Q=1\) as both \(L,T\) grow, the limits are \(2\pi\) for \(T=o(L)\) and \(1/2\) for \(L=o(T)\), uniformly in \(K\). Thus \(2\pi\) is a lower bound on the best universal constant. The recurrence at prime \(Q\) and \(T=Q^{-2}\) makes the ratio unbounded. Every fixed positive cutoff is admissible with a constant depending on it.
* **Theorem 4** uses \(T\) as a numerator bound and \(b:=AJ/T\) as the real radius. For \(k\ge2\), put \(P:=AT\), \(E_0:=AT^{2k-1}\), \(\mathcal L:=\log(3A)\), \(B:=2^{2k}-1-4k\) and \(B':=(k-1)^2\). For arbitrary fixed primitive arrays of modulus at most one, (S1) gives
\[
 P^{2k}K_{2k}\ll_k R(P^k+E_0\mathcal L^{B+1})
 +\frac{A^{2k}}{Rb}(P^k+E_0\mathcal L^{B'}).
\]
The short estimate \(K_{2k}\ll_k R/P^k+(A/T)^{k-1}/(RJ)\) holds through \(T\le A/\mathcal L^{(B+1)/(k-1)}\). At integer \(T=A\), take unit coefficients, \(R=1\) and \(J=\operatorname{lcm}(1,\ldots,2A)\). Every nonzero frequency difference integrates to zero, and the surviving coincidences exceed the proposed short scale by a factor of order at least \(\mathcal L^B\).

The short nonpermutation saving also follows from block counts of [Bloom and Kuperberg](https://arxiv.org/abs/2312.09021v2) and [Nouar on four terms](https://doi.org/10.5281/zenodo.25109588) and [longer sums](https://hexagonmath.org/pdf/2612.12721v1). [Keraitis](https://doi.org/10.5281/zenodo.25451450) gives a related power saving. [Pouly](https://hexagonmath.org/pdf/2612.06898v1) studies real frequencies in modular moments with structured coefficients. At full height the signed equation embeds into a rational stochastic row, connecting it with [de la Bretèche's asymptotic](https://doi.org/10.1093/qmath/hax006). Sections 7 and 8 prove the counting and modulus estimates directly. The classical unconditional Mertens bound used in Section 3 is available in [Lee and Leong](https://arxiv.org/abs/2208.06141).

## Reproduction

Compile from the paper directory with three passes of pdfLaTeX. The diagram and bibliography are included in the source. Run the verifier from the bundle directory with standard-library Python and assertions enabled.

~~~sh
(cd paper && for pass in 1 2 3; do pdflatex -halt-on-error -interaction=nonstopmode main.tex || exit 1; done)
python3 -I -B -W error verify_paper_bundle.py --dry
nice -n 12 python3 -I -B -W error verify_paper_bundle.py --full > replay.log
cmp replay.log verify_paper_bundle.log
~~~

The dry run checks syntax, arithmetic sentinels, author, source structure and excluded identifiers. The full run checks process priority, executes the finite tests and writes a single final success line. The arithmetic uses integers and rational fractions. The analytic proofs supply uniformity beyond the finite tests.

## Norm certificates

With \(y_i:=\log(m_i/n_i)\), \(D_{ij}:=m_i n_j-m_j n_i\) and \(\ell:=|I|\), centring the interval is a diagonal unitary. Orthogonality and inversion over character conductors give the normalised Gram entry within a fixed unit class
\[
 \frac{\ell\,\operatorname{sinc}((y_i-y_j)\ell/2)}{Q^2T+N/K}
 \sum_{\substack{Q/2<q\le Q\\(q,Km_in_im_jn_j)=1}}
 \sum_{d\mid(q,D_{ij})}\mu(q/d)\varphi(d).
\]
The factor \(\varphi(K)\) cancels. Swapping the two coordinates permutes inverse classes and negates every log difference, preserving the centred Gram. A full calculation enumerates every coprime input and removes only columns vanishing at \(K\). A restricted calculation bounds the norm on the stated subspace.

At \(Q=13,\ K=210,\ N=35490,\ T=1\) there are 13,896 surviving inputs in 48 classes. Class 17 supplies the certified lower endpoint on both intervals. The verifier asserts both enclosures.

| Interval | Inclusive enclosure for the normalised squared norm |
|---|---|
| \([T/2,T]\) | \([1230317,1230318]/4194304\) |
| \([-T,T]\) | \([3278210,3278211]/4194304\) |

At \(Q=1,\ T=2^{192},\ L=2^{384}\), the progression of \(2^{288}\) terms and the finite error estimate of Theorem 3 with \(H=2^{30}\) certify \(|\mathcal R-2\pi|<2^{-26}\). This evaluates the analytic inequalities at finite parameters. At \(L=2^{80}\) the smoothed interval bound gives \(|\mathcal R-1/2|<2^{-50}\). The short-interval tests use doubling identities for the recurrence, checking every odd index for \(d\le2048\) and selected indices for larger recurrences. The last two primes test the parameter inequalities only.

### Rounding and spectral bounds

Use \(2^{-256}\) as one unit. After binary range reduction the log series is \(2\sum_{j\ge0}z^{2j+1}/(2j+1)\) with \(0\le z\le1/3\). Truncation after 96 terms costs less than \(3/3^{193}\). The power errors obey \(e_{j+1}\le e_j/9+3\), hence stay below five units. Including term floors costs less than \(2^{14}\) units before restoring powers of two and \(2^{32}\) units per integer logarithm afterwards. The 80-term alternating arctangent series in Machin's formula for \(\pi\) costs less than \(2^{12}\) units including floors and first omitted terms.

The tested angles have magnitude at most \(2^{45}\). Input errors including multiplication by the half interval length cost at most \(2^{81}\) units. Halving to magnitude at most one, the cosine and sinc series through degree 104 have remainder at most \(1/106!\). The cosine term recurrence contracts errors by at least a factor two with at most two additional units per step. Both series together with the input truncation cost less than \(2^{10}\) units. Clipping to absolute value at most one preserves the error bound. Each doubling costs at most \(4e+2\) units from an error \(e\). Since sinc is 1-Lipschitz by its integral formula, \(2^{120}\) units cover the total error including the original angle.

Each entry factor has magnitude at most four. Scaling by \(2^{84}\) and flooring therefore costs at most two integer units per entry, or \(2m\) per block of order \(m\) by row sums. The lower bound is a Rayleigh quotient on an integer vector. For an upper certificate test the proposed multiple of the identity minus the rounded Gram. At a positive pivot \(p\) with \(m'\) remaining rows replace the Schur complement \(E-uu^t/p\) by
\[
 E-\lfloor uu^t/p\rfloor-m'I .
\]
The fractional parts form a symmetric matrix of absolute row sums at most \(m'\). The replacement is smaller in positive semidefinite order, so positive pivots through the last row suffice. Failed pivots only generate trial vectors. The endpoints include entry errors and are rounded outwards.

## Kernel certificates

On 3,584 points \(x=2^e(128+j)/128\), \(-12\le e\le15,\ 0\le j<128\), the enclosures for both subtracted densities multiplied by \(\max(1,x^2)\) lie inside \([161297,4231866]/4194304\). The tests cover \(D=8192\) and \(D=2^{260}\).

Integrating the explicit Euler–Maclaurin error in Section 3 twice gives
\(|h_0(y)-1/(12y^2)|\le1/(20y^4)\) for \(y\ge1\). Below 8 use the difference formula against 8. For \(w:=64-y^2\), the positive tail beyond \(n=192\) lies between
\[
 w\left(\frac1{2(n+1)^2}-\frac{64+y^2}{4n^4}\right)
 \quad\text{and}\quad \frac w{2n^2}
\]
by integral comparison and \((1+a)^{-1}(1+b)^{-1}\ge1-a-b\) for nonnegative \(a,b\). The checked width is below \(2^{-15}\). The starting error at 8 and fewer than 256 floors at scale \(2^{70}\) leave total error below \(1/8192\). Rounding down to one of 4,096 mantissas per octave adds at most \(1/4096\) since \(-1\le Eh_0\le0\).

For \(x<2\), sum the inversion through \(n:=\max(32,\lfloor8/x\rfloor)\). Each retained approximation costs at most \(1/2048\) before its harmonic weight, including division floors. Absolute summation of the preceding large-argument bounds makes the tail at most \(1/(24(nx)^2)+1/(80(nx)^4)\). For \(x\ge2\), truncating the main series for \(x^2p_0(x)\) at 64 costs at most \(1/(24\cdot64^2)+2/(20x^2)\) including the remainder.

The integral formula for \(p_0\) gives
\[
 \frac1{720}\le\max(1,x^2)p_0(x)\le\frac32 .
\]
For the lower bound integrate over \(xv\ge2\max(1,x)\) using \(B_1(v)\ge1/6\). For the upper bound use \(B_1\le3/2\) and \(-Eh_0(x)\le1/(6x^2)+1/(5x^4)\) above one. In either log coordinate \(a:=|\log x|/\tau\), with \(\tau=1\) or \(\log2\), the normalised input is bounded by \((3/2)\min(1,e^{2\tau a})\) on the whole real line when extended by the corresponding formula in Section 3. The tilted density or point mass at \(u\) is at most \(8\min(1,e^{2\tau u})/D\). Splitting its convolution at zero and \(a\) bounds the whole subtraction by \(12(a+2)/D\) by geometric summation or integration.

A further 450,912 parameter pairs check sufficient Fourier inequalities at \(B/L_0=2^{96}\). For \(\lambda\le2^{18}\) restrict the convolution to \([1/2,1]\). With \(m:=\lambda/d\), the density there before the factor \(m\) is at least \(\min(1,m^{-2})/1000\) by the preceding bounds at log distance below 4108. The ratio of translated to original Fourier weights is at least \(1/130\). The subtraction is at most \(2\lambda L_0/B\) relative to that weight. Indeed \(sG_0(s)\) increases from zero to \(1/2\), and the floor identity bounds partial sums of \(\mu(n)/n\) by two. Partial summation gives \(|G_0^\#(s)|\le1/s\), and the exponential moment doubles this bound after subtraction.

For larger \(\lambda\) put \(y:=\lambda L_0/B\). At \(y\le1/4\) the same bound gives \(W^\#(y)\ge(1-16/D)3/4-2y>1/6\). Otherwise opening the sum gives \(W^\#(y)=\sum_j\varphi(j)g(jy)/j^2\ge g(y)\). For \(z\ge2\max(y,1/y)\) the symmetric difference ratio in Section 3 is at least \(9/25\). The positive tilted tail above that threshold exceeds half by the mass formulae at these log distances, giving \(g(y)\ge\min(1,1/y)/30\). To bound the error, \(q(x):=W_0(\lambda/(dx))\) is increasing concave on \(x>0\), with initial slope \(\alpha:=\pi^2d/(6\lambda)\). The product \(e^{-|x|}q(|x|)\) has integral at most \(2\alpha\) and second derivative of total variation at most \(10\alpha\) by the product rule, including \(2\alpha\) at zero. The smaller Fourier bound is at most \(6\alpha\widehat f\). Summing the inversion with absolute weights and applying the symmetric subtraction costs at most \(1536\widehat f/\lambda\) for \(d\le2\). The verifier compares these rational bounds by cross multiplication.

The remaining checks cover the two chart projections, conductor inversion, complementary divisors, lifts at shared primes, prime-power supports, reverse solution of the numerator congruences, and the incidence ranks and exponent gaps through \(k=16\).

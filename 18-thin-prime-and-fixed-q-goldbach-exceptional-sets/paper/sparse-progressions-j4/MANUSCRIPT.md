# Binary Goldbach sums on sparse arithmetic progressions

[Manuscript (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Exact checks](verify_paper_bundle.py) · [Run log](verify_paper_bundle.log)

## The arithmetic result

Assume Dirichlet GRH. Fix an even step \(Q>0\) and even residue \(0\le h<Q\). Write \(H_m=Qm+h\), \(M=X/Q\), \(J=\log X\). Take any \(L\) consecutive targets in \([X,2X]\). On the complete list \(L=M+O(1)\).

Let \(K=Q/\varphi(Q)\), \(U=\{r\bmod Q:(r(h-r),Q)=1\}\) and \(T=K^2|U|/Q\). The singular series \(\mathfrak S(H)\) has factor \(p/(p-1)\) for \(p\mid H\) and \(1-(p-1)^{-2}\) otherwise. The factors at primes dividing \(Q\) multiply to \(T\) for every target. For \(Q=30\) the residues \(0\) and \(2\) give \(15/4\) and \(45/32\), respectively.

For fixed smooth compactly supported functions \(f_i\) on \((0,\infty)\), let \(R(H)\) count ordered prime pairs with weights \(\log p\log q\, f_1(p/X)f_2(q/X)\). Write \(v=J^2/(T\sqrt L)\). Theorem 1 gives, for \(v\le1\),

\[
\frac1L\sum_m\left|\frac{R(H_m)}{X\mathfrak S(H_m)}
 -(f_1*f_2)(H_m/X)\right|^2
 \ll_f v^{1/5}\log^{4/5}(3/v)\ll v^{1/7}\log(2/v).
\]

The first energy calculation gives the seventh-root rate directly. Grouping Fourier coefficients by size within each row improves the bound to the fifth-root rate. The complete list needs only the pointwise squared residue estimate. Moving windows on shorter segments use the integral estimate over every frequency band centered at zero.

* If \(LT^2/J^4\) tends to infinity at any rate, the ordinary ordered count \(r(H)\), normalized by \(H\mathfrak S(H)/J^2\), converges to one in mean square over the list.
* If \(LT\ge C_0J^2\) with a sufficiently large absolute constant, a positive proportion have \(\gg X\mathfrak S(H)/J^2\) representations.
* On complete lists the thresholds are \(MT^2/J^4\) tending to infinity and \(MT\ge C_0J^2\).

## Scope of sharpness

Theorem 2 starts with any prescribed sequence of segments whose lengths tend to infinity and a chosen member of each. For each conclusion a single nonnegative bounded multiplier on primes is used on both inputs. It preserves the principal terms, the squared residue estimate and the full frequency-band estimate at all scales. Failures occur on an infinite subsequence.

* At \(LT^2=O(J^4)\) the chosen member has zero weighted count. For every fixed \(c>0\), eventually a positive fraction have weighted count below \(cX\mathfrak S(H)/J^2\). The fraction may depend on \(c\). The weights on odd primes are zero or two.
* At \(LT=O(J^2)\) the whole selected segment can have zero count under any fixed cap greater than two. A cap of two suffices for complete lists.

The implied constants can depend on the prescribed upper multiple and the cap. These boundaries measure the strength of aggregate information when both inputs change. They imply no exceptional targets for ordinary primes and impose no individual character estimate on the changes.

## Comparison and verification

The [version 5 abstract of Karalis and Cleveland](https://api.datacite.org/dois/10.5281/zenodo.24943007) (7 December 2026) gives \(O(\theta^{-2}\sqrt m\log^3 N)\) deviations at tolerance \(\theta H\), uniformly in the step. At fixed tolerance this yields density one for \(m/\log^6 N\) tending to infinity. For bounded \(T\), the present result applies already at \(L=\lceil J^4\log\log J\rceil\), including fixed absolute tolerance for the full logarithmic count. The weighted threshold and arbitrary-step sharpness results go beyond the stated estimates. Priority remains subject to full-text verification of [version 5](https://doi.org/10.5281/zenodo.24943007).

Run the script with Python 3 and no arguments for the full checks. The optional dry run checks the publication files and the example only. The complete run uses integer and rational arithmetic to test character orthogonality, lifted principal phases, local sieve factors, singular tails, both energy calculations, 6,427 orbits, 2,075,150 color tests and 939,264 ordered positions. These finite checks supplement the analytic proofs.

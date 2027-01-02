# Polynomial Goldbach pairs with prescribed coefficients and congruences

[Manuscript](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Verification program](verify_paper_bundle.py) · [Verification log](verify_paper_bundle.log)

## Result

Fix a finite field of order q and a unit λ. Count monic irreducibles X of degree n for which Y = λX + H is also monic and irreducible of degree n. The nonzero polynomial H has degree at most n and coefficient 1 − λ at degree n. Prescribe the next a coefficients below the leading term of X and a residue r modulo any monic Q. The length d = a + deg Q includes all multiplicities.

The residue must make r and λr + H units modulo Q. Over the binary field, T(T + 1) must also divide H. The choice λ = −1 gives sums, and λ = 1 gives shifts.

For each monic prime π of norm m, put Uπ := 1 − 1/m and Vπ := 1 − (2 − 1[π divides H])/m. Let S be the product of Vπ/Uπ² over all primes and VQ the product of Vπ over distinct primes dividing Q. The prediction for one class is qⁿ⁻ᵈ S/(n² VQ). There are qᵈ VQ admissible classes.

* For each fixed q, every admissible class receives at least 3/5 of its prediction for all sufficiently large n when d ≤ εq n for some εq > 0.
* In characteristics two and three the ratio tends uniformly to one for d = o(n). In characteristic two the upper limit of the absolute relative error is at most κ for d ≤ κ¹⁰⁰⁰⁰ n and fixed 0 < κ ≤ 10⁻¹⁰⁰⁰.
* In characteristics at least five the sublinear upper bound for the absolute relative error is 0.397333503283433615. Its gap of 0.002666496716566385 below 2/5 yields the linear allowance by contradiction. Section 8 gives explicit simultaneous auxiliary lengths for fixed characteristic and slack. The resulting general εq and starting degree are existential.

## Proof and scope

The argument counts within one class. Inclusion and exclusion on labelled factors cancel the term in which both selected subsets are empty. In characteristic two, the local sign depends on both a value and its derivative. A complete cubic sum controls the two coordinates. In characteristic three, the unit condition stays on the test during translation. In larger characteristic, an estimate for smooth polynomials with varying data and a finite bound on the remaining degree pairs give the stated error.

[Du, Shen and Wang](https://hexagonmath.org/2612.03481v2) and [Du](https://hexagonmath.org/2612.02006v1) treat unrestricted problems. [Chen](https://hexagonmath.org/2612.01695v1) treats adjacent degrees and supplies critical polynomial estimates. The extension here concerns simultaneous growing leading and congruence data on one summand, for equal degrees and every compatible affine slope. The proof uses published and preprint estimates cited in the text. Appendix B specifies eight finite Lean 4 targets. Formal verification remains open.

## Finite checks

Run `python3 verify_paper_bundle.py` with assertions enabled and Python 3.10 or later. The standard library suffices. The program checks the rational inequalities, the 558,096 grid cells, finite instances of the two-coordinate sum, the cutoff conventions, and the two manuscript files. Only a full successful run ends with PASS.

For q = 4, write α² = α + 1. With n = 10, a = 1, Q = T⁴ + T² + α + 1 and Y = X + 1, the count is 6,772 pairs across 896 admissible classes. Six classes are empty. Each has zero coefficient at degree nine and residue α, α + 1, T², T² + 1, T² + α or T² + α + 1. This finite example at d/n = 1/2 does not determine an asymptotic threshold.

The separate [direct enumeration](recount_p3.cpp) covers 12,586,387,194 legal instances across 28 rows in the [enumeration log](recount_p3.log). Reproduce it with a C++17 compiler supporting 128-bit integers using `c++ -O3 -std=c++17 recount_p3.cpp -o recount && ./recount`. The Python suite checks the recorded total and independently recomputes the four-element example. Finite agreement does not establish the limiting estimates.

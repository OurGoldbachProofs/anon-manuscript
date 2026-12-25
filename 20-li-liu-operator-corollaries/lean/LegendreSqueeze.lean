import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LegendreSqueeze

/-- The exact piece selection for ordered coordinates (largest first). -/
noncomputable def supplement (a x y v fee : ℝ) : ℝ :=
  if x + (2-2*a) < y+v ∨ y + (2-2*a) < x then fee else 0

theorem supplementNonneg (a x y v fee : ℝ) (h : 0 ≤ fee) :
    0 ≤ supplement a x y v fee := by unfold supplement; split <;> simp [h]

theorem oneLong (a p q x y v fee : ℝ) (total : 2 ≤ p+q+x+y+v)
    (f : p+x < a) (g : q+x < a) :
    supplement a x y v fee = fee := by
  exact ite_eq_left (Or.inl (by linarith))

theorem twoLong (a p x y v fee : ℝ) (f : 2-a < p+x) (g : p+y < a) :
    supplement a x y v fee = fee := by
  exact ite_eq_left (Or.inr (by linarith))

/-- Affine interpolation, with repeated vertex labels allowed. -/
theorem vertexMinimum {ι : Type} (I : Finset ι) (w u : ι → ℝ) (d : ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hs : ∑ i ∈ I, w i = 1)
    (hv : ∀ i ∈ I, d ≤ u i) : d ≤ ∑ i ∈ I, w i * u i := by
  calc
    d = ∑ i ∈ I, w i * d := by rw [← Finset.sum_mul, hs, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i h => mul_le_mul_of_nonneg_left (hv i h) (hw i h)

/-- Certify the exact rational vertex threshold after integer rounding. -/
theorem roundedCorner (p q r K : ℝ) (h : 6-2*K ≤ p + 10*q + r)
    : 1-5+(10-K) - (p + 10*q) - K - r ≤ 0 := by
  linarith

/-- A single inequality covers both unsplit cells and upper-end cells.
    Here J counts short pairs, K short triples and R central pairs. -/
theorem five (J K R fee : ℝ) (partition : J + K + R = 10)
    (nonneg : 0 ≤ fee)
    (cell : K+R < 3 → 6 - 2*(K+R) ≤ fee) :
    1-5+J-K-fee ≤ R := by
  by_cases e : K+R < 3
  · linarith [cell e]
  · linarith

theorem six (J K R fee : ℝ) (edges : J ≤ 15) (covers : 10 ≤ K+R)
    (nonneg : 0 ≤ fee) : 1-6+J-K-fee ≤ R := by linarith

theorem many (s J K fee : ℝ) (hs : 6 ≤ s)
    (e : 2*J ≤ s*(s-1)) (t : s*(s-1)*(s-2) ≤ 12*K)
    (c : 0 ≤ fee) : 1-s+J-K-fee ≤ 0 := by
  have he : 0 ≤ (s-1)*(s-2)*(s-6) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  linarith

theorem smallCount (s J K fee : ℝ)
    (cases : (s=1 ∧ J=0 ∧ K=0) ∨ (s=2 ∧ J≤1 ∧ K=0) ∨
      (s=3 ∧ ((J=0 ∧ K=0) ∨ (J=3 ∧ K=1))) ∨
      (s=4 ∧ ((J≤3 ∧ K=0) ∨ (J=6 ∧ K=4))))
    (nonneg : 0 ≤ fee) : 1-s+J-K-fee ≤ 0 := by
  rcases cases with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,⟨_,_⟩|⟨_,_⟩⟩|⟨_,⟨_,_⟩|⟨_,_⟩⟩ <;> linarith

theorem primeSide (s J K fee : ℝ)
    (cases : (s=0 ∧ J=0 ∧ K=0) ∨ (s=2 ∧ J=0 ∧ K=0) ∨
      (s=3 ∧ J=3 ∧ K=0) ∨ (s=4 ∧ J=6 ∧ K=4) ∨ (s=5 ∧ J=10 ∧ K=10))
    (nonneg : 0 ≤ fee) : 1-s+J-K-fee ≤ 1 := by
  rcases cases with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> linarith

theorem splitGap (a p d δ : ℝ) (short : d < a) (top : 1-δ ≤ p+d) :
    1-a-δ < p := by linarith

theorem singleAssignment {ι : Type} (I : Finset ι) (w : ι → ℝ) (M : ℝ)
    (bound : ∀ i ∈ I, |w i| ≤ M) : |∑ i ∈ I, w i| ≤ I.card * M := by
  apply (Finset.abs_sum_le_sum_abs w I).trans
  simpa using Finset.sum_le_sum bound

/-- The five-point inequalities with a detected triple expressed in
    the nonnegative loss variables of the one-large-prime tests. -/
theorem dualRows (overlap single pairs triples h k : ℝ)
    (source : h = 6-2*k+single-pairs+overlap-triples)
    (hs : 0 ≤ single) (ho : 0 ≤ overlap) (sign : h ≤ 0) :
    6-2*k ≤ pairs+triples := by linarith

theorem voronoi (s t : ℝ) (total : s+t=0) (a : ℝ)
    (spread : (5-a)*s-a*t ≤ a*(5-a)) :
    5*s ≤ a*(5-a) := by
  linarith only [spread, congrArg (fun x : ℝ => a*x) total]

theorem dualCost (T pay single charge rest : ℝ)
    (t : 70883360/100000000 ≤ T) (p : 29137233/100000000 ≤ pay)
    (bound : charge ≤ single) (h : pay-charge ≤ rest) :
    1+1/5000 < T+single+rest := by linarith

end LegendreSqueeze
#print axioms LegendreSqueeze.supplementNonneg
#print axioms LegendreSqueeze.oneLong
#print axioms LegendreSqueeze.twoLong
#print axioms LegendreSqueeze.vertexMinimum
#print axioms LegendreSqueeze.roundedCorner
#print axioms LegendreSqueeze.five
#print axioms LegendreSqueeze.six
#print axioms LegendreSqueeze.many
#print axioms LegendreSqueeze.smallCount
#print axioms LegendreSqueeze.primeSide
#print axioms LegendreSqueeze.splitGap
#print axioms LegendreSqueeze.singleAssignment
#print axioms LegendreSqueeze.dualRows
#print axioms LegendreSqueeze.voronoi
#print axioms LegendreSqueeze.dualCost

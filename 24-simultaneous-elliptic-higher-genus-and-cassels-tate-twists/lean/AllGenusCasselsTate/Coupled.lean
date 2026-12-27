import AllGenusCasselsTate.Laurent
import AllGenusCasselsTate.Alternating

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace AllGenusCasselsTate

namespace Laurent
open Matrix Polynomial
noncomputable section
variable {K I α : Type} [Field K] [CharP K 2] [Fintype I] [DecidableEq I]

/-- A congruence chart for M + X C. The second block indexes a basis of ker M. -/
structure Chart (p : K[X]) (r d : ℕ) where
  pivot : Matrix (Fin r) (Fin r) K
  top : Matrix (Fin r) (Fin r) K
  cross : Matrix (Fin r) (Fin d) K
  restricted : Matrix (Fin d) (Fin d) K
  scale : K
  unit : scale ≠ 0
  regular : pivot.det ≠ 0
  sym : restricted.IsSymm
  diag : ∀ i, restricted i i = 0
  congruence : p = C scale * (normal pivot top cross restricted).det

theorem first_possible {p : K[X]} {r d h : ℕ} (c : Chart p r d) (hd : h ≤ d) :
    (liftSeries p).coeff h ≠ 0 ↔ d = h ∧ Function.Injective c.restricted.mulVec := by
  conv_lhs => rw [read,c.congruence,coeff_C_mul,← read,ne_eq,mul_eq_zero,not_or]
  by_cases e : d = h
  · subst h
    have b := pivot_pf c.pivot c.top c.cross c.restricted c.sym c.diag
    rw [Fintype.card_fin] at b
    rw [b, ← Matching.nonsingular _ c.sym c.diag]
    simp [c.unit,c.regular]
  have z := vanishing c.pivot c.top c.cross c.restricted h
    (by rw [Fintype.card_fin];omega)
  simp [z,e]

/-- The binary specialization simultaneously hits the nullity floor and avoids the
degeneracy locus of the alternating form on the moving kernel. -/
theorem simultaneous_laurent_lifting (A : Matrix I I K[X]) (B : α → Matrix I I K[X])
    (S : Finset α) (ha : A.IsSymm) (hb : ∀ i, thin (B i))
    (r d : (α → K) → ℕ) (charts : ∀ z, Chart (value A B S z).det (r z) (d z))
    (t : ℕ) (floorBound : ∀ z, 2*t ≤ d z)
    (z : α → K) (minimal : d z = 2*t) (regular : Function.Injective (charts z).restricted.mulVec) :
    ∃ w : α → K, (∀ i, w i = 0 ∨ w i = 1) ∧ d w = 2*t ∧
      Function.Injective (charts w).restricted.mulVec := by
  have nz := (first_possible (charts z) (floorBound z)).mpr ⟨minimal,regular⟩
  obtain ⟨w,hw,he⟩ := descend A B S ha hb z (2*t) nz
  exact ⟨w,hw,(first_possible (charts w) (floorBound w)).mp he⟩

end
end Laurent

namespace Barriers
open Matrix Polynomial
variable {K : Type} [Field K]

noncomputable def conflict (z : K) : Matrix (Fin 3) (Fin 3) K[X] :=
  !![Polynomial.C z, 0, 0; 0, 0, Polynomial.X * Polynomial.C (1-z);
    0, Polynomial.X * Polynomial.C (1-z), 0]

theorem conflict_lead (z : K) :
    (conflict z).det = Polynomial.X^2 * Polynomial.C (-(z*(1-z)^2)) := by
  simp [conflict,det_fin_three]
  ring

theorem conflict_exact (z : K) : (conflict z).det ≠ 0 ↔ z ≠ 0 ∧ z ≠ 1 := by
  rw [conflict_lead]
  rw [ne_eq, mul_eq_zero, not_or, Polynomial.C_eq_zero]
  simp [sub_eq_zero,ne_comm]

def plane (z : K) : Matrix (Fin 2) (Fin 2) K := !![0,z;z,0]

theorem rank_four_boundary (z : K) :
    (fromBlocks (plane z) 0 0 (plane (1-z))).det ≠ 0 ↔ z ≠ 0 ∧ z ≠ 1 := by
  rw [det_fromBlocks_zero₁₂]
  simp [plane,det_fin_two,sub_eq_zero,ne_comm]

theorem binary_failure (z : F) :
    (conflict z).det = 0 ∧ (fromBlocks (plane z) 0 0 (plane (1-z))).det = 0 := by
  have hz : z = 0 ∨ z = 1 := (by decide : ∀ a : F, a = 0 ∨ a = 1) z
  constructor
  · by_contra e
    exact hz.elim (conflict_exact z |>.mp e).1 (conflict_exact z |>.mp e).2
  · by_contra e
    exact hz.elim (rank_four_boundary z |>.mp e).1 (rank_four_boundary z |>.mp e).2

theorem over_extension (z : K) (h : z^2 + z + 1 = 0) [CharP K 2] :
    (conflict z).det ≠ 0 ∧ (fromBlocks (plane z) 0 0 (plane (1-z))).det ≠ 0 := by
  rw [conflict_exact,rank_four_boundary,and_self]
  constructor
  · intro e
    simp [e] at h
  · intro e
    rw [e,one_pow,CharTwo.add_self_eq_zero,zero_add] at h
    exact one_ne_zero h

end Barriers

end AllGenusCasselsTate

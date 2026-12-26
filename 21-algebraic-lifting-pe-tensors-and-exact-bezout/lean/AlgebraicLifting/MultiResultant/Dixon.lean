import AlgebraicLifting.MultiResultant.DixonVanishing
import AlgebraicLifting.MultiResultant.DixonUnit
import AlgebraicLifting.MultiResultant.DixonDegree
import AlgebraicLifting.MultiResultant.Gcd

/-! The classical Dixon determinant generates the integral incidence ideal. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResultant
open EffectiveNS.Biprojective MvPolynomial Dixon
variable {a b : ℕ}

def dixonDet (a b : ℕ) : CoeffRing (degs a b) :=
  (Dixon.matrix (X : Index (degs a b) → CoeffRing (degs a b))).det

theorem dixon_nonzero (ha : 0 < a) (hb : 0 < b) : dixonDet a b ≠ 0 := by
  obtain ⟨_,hu⟩ := unit_value ha hb
  exact fun h => hu.ne_zero ((congrArg _ h).trans (map_zero _))

theorem positive_table (ha : 0 < a) (hb : 0 < b) : ∀ i j, 0 < degs a b i j := by
  intro i j
  fin_cases j <;> first | exact ha | exact hb

theorem dixon_det_eq_resultant (ha : 0 < a) (hb : 0 < b) :
    let d := degs a b
    let res := EffectiveNS.Biprojective.resultant d
      (EffectiveNS.Biprojective.meets_of_pos (positive_table ha hb))
    dixonDet a b = res ∨ dixonDet a b = -res := by
  obtain ⟨c,hc⟩ := unit_value ha hb
  refine Bi.sign_of_degree (positive_table ha hb) (resultant_dvd_det ha hb _) ?_ hc
  intro i j k _ _ _ f
  exact (degree_bound a b ⟨i,f⟩).trans_eq (show 2*a*b = a*b + a*b by ring)

theorem dixon_specialization {R : Type} [CommRing R] (c : Index (degs a b) → R) :
    spec c (dixonDet a b) = (Dixon.matrix c).det := by
  have he : spec c ∘ X = c := funext fun i => eval₂Hom_X' _ _ i
  rw [dixonDet,RingHom.map_det,RingHom.mapMatrix_apply,map_matrix,he]

variable {K : Type} [Field K] [IsAlgClosed K]

theorem dixon_iff (ha : 0 < a) (hb : 0 < b) (c : Index (degs a b) → K) :
    (Dixon.matrix c).det = 0 ↔
      ∃ x : EffectiveNS.Biprojective.Coord → K,
        EffectiveNS.Biprojective.Admissible x ∧ ∀ i, EffectiveNS.Biprojective.value c i x = 0 := by
  rw [← dixon_specialization,← EffectiveNS.Biprojective.resultant_iff
    (EffectiveNS.Biprojective.meets_of_pos (positive_table ha hb))]
  rcases dixon_det_eq_resultant ha hb with h|h <;> simp [h]

theorem dixon_forms_iff (ha : 0 < a) (hb : 0 < b)
    {f : Fin 3 → MvPolynomial EffectiveNS.Biprojective.Coord K}
    (hf : ∀ i, MixedVolume.BlockHomogeneous (Sum.elim id id) (degs a b i) (f i)) :
    (Dixon.matrix (EffectiveNS.Biprojective.coefficients (degs a b) f)).det = 0 ↔
      ∃ x : EffectiveNS.Biprojective.Coord → K, (∀ j, ∃ i, Sum.elim id id i = j ∧ x i ≠ 0) ∧
        ∀ i, eval x (f i) = 0 := by
  rw [← dixon_specialization,← bihomogeneous_resultant_iff
    (EffectiveNS.Biprojective.meets_of_pos (positive_table ha hb)) hf]
  rcases dixon_det_eq_resultant ha hb with h|h <;> simp [h]

end AlgebraicLifting.MultiResultant

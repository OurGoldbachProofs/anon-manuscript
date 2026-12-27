module
public import EffectiveModularCurvesAndIsogenies.ModularIsogenyInterfaces
public import EffectiveModularCurvesAndIsogenies.RamifiedLines

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveModularCurvesAndIsogenies
open Real

/-- A shear uses the inverse of a leading coefficient prime to the level.
    The change of basis sends a radical vector to the second coordinate. -/
theorem radical_basis {p A B C t : ℤ} (det : A*C-B^2 = p) (inv : p ∣ A*t-1) :
    ∃ b c : ℤ, B-A*(B*t) = p*b ∧ C-2*B*(B*t)+A*(B*t)^2 = p*c ∧
      A*c-p*b^2 = 1 := by
  obtain ⟨s,hs⟩ := inv
  refine ⟨-B*s, C*(-s)+B^2*t*s+t, ?_⟩
  have e : B-A*(B*t) = p*(-B*s) := by linear_combination -B*hs
  have f : C-2*B*(B*t)+A*(B*t)^2 = p*(C*(-s)+B^2*t*s+t) := by
    linear_combination (B^2*t-C)*hs + t*det
  exact ⟨e, f, by linear_combination (1+B^2*s)*hs - s*det⟩

theorem polarization_determinant {a b c p : ℤ} (h : a*c-p*b^2 = 1) :
    Matrix.det !![a,p*b;p*b,p*c] = p ∧
    (!![a,p*b;b,c] : Matrix (Fin 2) (Fin 2) ℤ) * !![c,-p*b;-b,a] = 1 := by
  constructor
  · rw [Matrix.det_fin_two]
    dsimp
    linear_combination p*h
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    all_goals first | ring1 | linear_combination h

theorem even_discriminant {A B C p : ℤ} (h : A*C-B^2 = p) :
    (2*B)^2-4*A*C = -4*p := by linear_combination -4*h

/-- A deliberately coarse inequality sufficient for inversion. -/
def ClassEstimate (q h : ℕ) : Prop :=
  0 < h ∧ (10^10 ≤ q → Real.sqrt q ≤ 128 * h * log q)

theorem class_inversion {q h : ℕ} (est : ClassEstimate q h) : q ≤ (512*h)^4 := by
  obtain ⟨hh,est⟩ := est
  by_cases hq : 10^10 ≤ q
  · let t := Real.sqrt (Real.sqrt q)
    have hp : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have ht : 0 < t := by unfold t; positivity
    have h2 : t^2 = Real.sqrt q := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h4 : t^4 = (q : ℝ) := by rw [show 4 = 2*2 by decide, pow_mul, h2, Real.sq_sqrt hp.le]
    have hl : log q ≤ 4*t := by
      have he := congrArg Real.log h4
      rw [Real.log_pow] at he
      push_cast at he
      linarith only [he, Real.log_le_sub_one_of_pos ht]
    have bound : t ≤ 512*h := by
      apply le_of_mul_le_mul_right _ ht
      linarith only [h2, est hq, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) h)]
    have hf := pow_le_pow_left₀ ht.le bound 4
    rw [h4] at hf
    exact_mod_cast hf
  · have hh' : 512 ≤ 512*h := by omega
    exact le_trans (by omega : q ≤ 512^4) (Nat.pow_le_pow_left hh' _)

theorem cm_discriminant_gate {q h d : ℕ} (est : ClassEstimate q h) (small : h ≤ d) :
    q ≤ (512*d)^4 := by
  apply (class_inversion est).trans
  gcongr

theorem quadratic_zero_transfer {K : Type*} [Field K] [NumberField K] {Z L : ℂ → ℂ}
    (erh : DedekindERH K Z)
    (factor : ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = riemannZeta s * L s)
    (s : ℂ) (a : 0 < s.re) (b : s.re < 1) (hz : L s = 0) : s.re = 1/2 :=
  erh.zeros s a b (by rw [factor s a b, hz, mul_zero])

def markingDegree (d : ℕ) := d * ((29^2-1)*(29^2-29))

def isogenyPrimeCap (U : ℕ → ℕ) (d : ℕ) :=
  max 29 ((1024 * U (markingDegree d))^4)

theorem surface_count {F S : Type*} {degree : F → ℕ} {rational : F → Set S}
    {U : ℕ → ℕ} (bound : SurfacePointBound degree rational U)
    {d k : ℕ} {L : F} (size : degree L ≤ markingDegree d)
    (assign : Fin k → (rational L) × Bool) (inj : Function.Injective assign) :
    k ≤ 2 * U (markingDegree d) := by
  have : Finite (rational L) := Set.finite_coe_iff.mpr (bound.finite L)
  have h := Nat.card_le_card_of_injective assign inj
  rw [Nat.card_prod, Nat.card_coe_set_eq, Nat.card_fin, Nat.card_eq_fintype_card (α:=Bool),
    Fintype.card_bool] at h
  exact h.trans (by rw [mul_comm]; exact Nat.mul_le_mul_left 2 (bound.bound L _ size))

theorem polarization_bound {F S : Type*} {degree : F → ℕ} {rational : F → Set S}
    {U : ℕ → ℕ} (bound : SurfacePointBound degree rational U)
    {d p q h k : ℕ} (disc : p ≤ q) (order : h ≤ k) (est : ClassEstimate q h)
    {L : F} (size : degree L ≤ markingDegree d) (assign : Fin k → (rational L) × Bool)
    (inj : Function.Injective assign) : p ≤ isogenyPrimeCap U d := by
  have hs := surface_count bound size assign inj
  apply le_trans disc
  apply le_trans (class_inversion est)
  apply le_trans _ (le_max_right _ _)
  exact Nat.pow_le_pow_left (by omega) _

#print axioms radical_basis
#print axioms polarization_determinant
#print axioms even_discriminant
#print axioms class_inversion
#print axioms cm_discriminant_gate
#print axioms quadratic_zero_transfer
#print axioms surface_count
#print axioms polarization_bound
end EffectiveModularCurvesAndIsogenies

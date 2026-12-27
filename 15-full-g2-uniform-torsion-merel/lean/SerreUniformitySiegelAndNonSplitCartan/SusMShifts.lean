import SerreUniformitySiegelAndNonSplitCartan.SusAssembly

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan
open Matrix
open scoped MatrixGroups commutatorElement

variable {R : Type} [CommRing R]

noncomputable def balancedScale (u : Rˣ) : GL (Fin 2) R :=
  GeneralLinearGroup.mk'' !![(u : R),0;0,((u⁻¹ : Rˣ) : R)] (by simp)

theorem balancedVal (u : Rˣ) :
    (balancedScale u).val = !![(u : R),0;0,((u⁻¹ : Rˣ) : R)] := rfl

theorem balancedDet (u : Rˣ) : GeneralLinearGroup.det (balancedScale u) = 1 := by
  apply Units.ext
  change (balancedScale u).val.det = 1
  simp [balancedVal]

theorem balancedReduction {A : Type} [CommRing A] (f : R →+* A)
    {u : Rˣ} (h : f (u : R) = 1) : GeneralLinearGroup.map f (balancedScale u) = 1 := by
  have hi : f ((u⁻¹ : Rˣ) : R) = 1 := by
    change f u.inv = 1
    simpa only [map_mul, map_one, h, one_mul] using congrArg f (u.val_inv)
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [balancedVal,hi,h]

def Marginal (H : Subgroup IntegralGroup) (p : Nat.Primes) (e : ℕ) : Prop :=
  ∀ x : LocalGroup p, GeneralLinearGroup.det x = 1 →
    GeneralLinearGroup.map (PadicInt.toZModPow e) x = 1 → ∃ h ∈ H, h p = x

theorem marginalComm {H : Subgroup IntegralGroup} {p : Nat.Primes} {e : ℕ}
    (mh : Marginal H p e) (x y : LocalGroup p)
    (dx : GeneralLinearGroup.det x = 1) (dy : GeneralLinearGroup.det y = 1)
    (hx : GeneralLinearGroup.map (PadicInt.toZModPow e) x = 1)
    (hy : GeneralLinearGroup.map (PadicInt.toZModPow e) y = 1) :
    ∃ g : slice H, g.val p = ⁅x,y⁆ := by
  obtain ⟨a,ha,ea⟩ := mh x dx hx
  obtain ⟨b,hb,eb⟩ := mh y dy hy
  refine ⟨⟨⁅a,b⁆,Subgroup.commutator_le_self _ (Subgroup.commutator_mem_commutator ha hb),?_⟩,?_⟩
  · change determinant ⁅a,b⁆ = 1
    rw [map_commutatorElement, commutatorElement_def, mul_right_comm, mul_inv_cancel_right,
      mul_inv_cancel]
  · simp [commutatorElement_def, ea, eb]

theorem upperPowers (x : R) (n : ℕ) :
    (upperStep x) ^ n = upperStep (↑n * x) := by
  induction n with
  | zero =>
    apply GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [upperStepVal]
  | succ n ih =>
    rw [pow_succ, ih]
    apply GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Units.val_mul, upperStepVal, Matrix.mul_apply, Fin.sum_univ_two, add_mul, add_comm]

theorem upperShift (r x : R) (u : Rˣ) (hu : (u : R) = 1 + 2*r) :
    ⁅balancedScale u, upperStep (r*x)⁆ = upperStep (4*r^2*(1+r)*x) := by
  apply commutatorFromSquare
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Units.val_mul, upperStepVal, balancedVal, Matrix.mul_apply, Fin.sum_univ_two]
  have h : (1+2*r) * ((u⁻¹ : Rˣ) : R) = 1 := hu ▸ u.val_inv
  rw [hu]
  linear_combination -(1+2*r)*r*x*h

theorem upperSource {H : Subgroup IntegralGroup} {p : Nat.Primes} {e : ℕ}
    (he : 0 < e) (mh : Marginal H p e) (z : PadicInt p.val) :
    let r := (p.val : PadicInt p.val) ^ e
    ∃ g : slice H, g.val p = upperStep (4*r^2*(1+r)*z) := by
  intro r
  obtain ⟨u, hu⟩ : IsUnit (1+2*r) := by
    simpa only [r,mul_comm] using onePlusLevelUnit he (2 : PadicInt p.val)
  have f : PadicInt.toZModPow e r = 0 := pLevelZero _ _
  have a : PadicInt.toZModPow e (u : PadicInt p.val) = 1 := by simp [hu,f]
  rw [← upperShift r z u hu]
  apply marginalComm mh _ _ (balancedDet _) _ (balancedReduction _ a) (upperStepReduces _ f z)
  apply Units.ext
  change (upperStep (r*z)).val.det = 1
  simp [upperStepVal]

theorem lowerPowers (x : R) (n : ℕ) :
    (lowerStep x) ^ n = lowerStep (↑n * x) := by
  induction n with
  | zero =>
    apply GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [lowerStepVal]
  | succ n ih =>
    rw [pow_succ, ih]
    apply GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Units.val_mul, lowerStepVal, Matrix.mul_apply, Fin.sum_univ_two, add_mul, add_comm]

theorem lowerShift (r x : R) (u : Rˣ) (hu : (u : R) = 1 + 2*r) :
    ⁅balancedScale u⁻¹, lowerStep (r*x)⁆ = lowerStep (4*r^2*(1+r)*x) := by
  apply commutatorFromSquare
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Units.val_mul, lowerStepVal, balancedVal, Matrix.mul_apply, Fin.sum_univ_two]
  have h : (1+2*r) * ((u⁻¹ : Rˣ) : R) = 1 := hu ▸ u.val_inv
  rw [hu]
  linear_combination -(1+2*r)*r*x*h

theorem lowerSource {H : Subgroup IntegralGroup} {p : Nat.Primes} {e : ℕ}
    (he : 0 < e) (mh : Marginal H p e) (z : PadicInt p.val) :
    let r := (p.val : PadicInt p.val) ^ e
    ∃ g : slice H, g.val p = lowerStep (4*r^2*(1+r)*z) := by
  intro r
  obtain ⟨u, hu⟩ : IsUnit (1+2*r) := by
    simpa only [r,mul_comm] using onePlusLevelUnit he (2 : PadicInt p.val)
  have f : PadicInt.toZModPow e r = 0 := pLevelZero _ _
  have a : PadicInt.toZModPow e (u : PadicInt p.val) = 1 := by simp [hu,f]
  have b : PadicInt.toZModPow e ((u⁻¹ : (PadicInt p.val)ˣ) : PadicInt p.val) = 1 := by
    change PadicInt.toZModPow e u.inv = 1
    simpa only [map_mul, map_one, a, one_mul] using congrArg (PadicInt.toZModPow e) u.val_inv
  rw [← lowerShift r z u hu]
  apply marginalComm mh _ _ (balancedDet _) _ (balancedReduction _ b) (lowerStepReduces _ f z)
  apply Units.ext
  change (lowerStep (r*z)).val.det = 1
  simp [lowerStepVal]


end SerreUniformitySiegelAndNonSplitCartan

import KugaSatakeCliffordLifting.KscSixSpace
import KugaSatakeCliffordLifting.KscFixFour

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace KugaSatakeCliffordLifting

open CliffordAlgebra
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {Q : QuadraticForm K V} {R : QuadraticForm K W}
open Matrix
variable [CharZero K] (D : Orthogonal Q 4)

omit [CharZero K] in
theorem lastFixed (a : CliffordAlgebra Q) (h : ∀ j : Fin 5, j ≠ 4 → Commute a (ι Q (D.b j))) :
    Commute a (ι Q (D.b 4)) := by
  let r := axisUnit D 0 * axisUnit D 1 * (axisUnit D 2 * axisUnit D 3)
  have e : Commute a r.val :=
    ((h 0 (by decide)).mul_right (h 1 (by decide))).mul_right
      ((h 2 (by decide)).mul_right (h 3 (by decide)))
  have eq : a * (r.val * ι Q (D.b 4)) = r.val * ι Q (D.b 4) * a := (volCommutes D a).symm
  rw [← mul_assoc,e.eq,mul_assoc,mul_assoc] at eq
  exact r.isUnit.mul_left_cancel eq

include D in
theorem fiveLipschitz (u : (CliffordAlgebra Q)ˣ) (he : u.val ∈ even Q)
    (hu : normalizes u) : u ∈ lipschitzGroup Q := by
  let := quinaryAz D
  obtain ⟨g,hg,ge,c⟩ := fixFour D u hu (Finset.univ.erase 4) (by simp)
  let a : even Q := ⟨(g*u).val, mul_mem ge he⟩
  have h (j : Fin 5) (hj : j ≠ 4) : Commute a.val (ι Q (D.b j)) := c j (by simp [hj])
  have hc (j : Fin 5) : a.val * ι Q (D.b j) = ι Q (D.b j) * a.val := by
    by_cases hj : j = 4
    · subst j; exact lastFixed D _ h
    exact h j hj
  have hv (v) : a.val * ι Q v = ι Q v * a.val := by
    rw [← D.b.sum_repr v]
    simp only [map_sum,map_smul,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,hc]
  have center : a ∈ Subalgebra.center K (even Q) := by
    apply Subalgebra.mem_center_iff.mpr
    intro x
    have f (y : CliffordAlgebra Q) : y * a.val = a.val * y := by
      induction y using CliffordAlgebra.left_induction with
      | algebraMap r => exact Algebra.commutes _ _
      | add _ _ hx hy => rw [add_mul,mul_add,hx,hy]
      | ι_mul _ v hx => rw [mul_assoc,hx,← mul_assoc,← hv,mul_assoc]
    exact Subtype.ext (f x.val)
  obtain ⟨r,hr⟩ := Algebra.mem_bot.mp (Algebra.IsCentral.out center)
  have er : (g*u).val = algebraMap K _ r := congrArg Subtype.val hr.symm
  let v := vu _ (D.regular 0)
  have hh : (g*u)*v ∈ lipschitzGroup Q := by
    apply Subgroup.subset_closure
    refine ⟨r • D.b 0, ?_⟩
    rw [Units.val_mul,er,map_smul,Algebra.smul_def]
    rfl
  have hm : g*u ∈ lipschitzGroup Q := by
    simpa [v] using (lipschitzGroup Q).mul_mem hh ((lipschitzGroup Q).inv_mem (vectorIn _ (D.regular 0)))
  simpa using (lipschitzGroup Q).mul_mem ((lipschitzGroup Q).inv_mem hg) hm

variable (P : even Q ≃ₐ[K] FourMat K)
  (hp : ∀ x, (P x)ᵀ * symplectic K = symplectic K * P (revE x))
include D hp

theorem symplecticLift (a : even Q) (ha : (P a)ᵀ * symplectic K * P a = symplectic K) :
    a.val ∈ spinGroup Q := by
  rw [hp,mul_assoc,← map_mul] at ha
  have t : revE a * a = 1 := P.injective (cancelSympl (by rw [ha,map_one,mul_one]))
  have hn : star a.val * a.val = 1 := by
    rw [star_def,involute_eq_of_mem_even a.property]
    exact congrArg Subtype.val t
  let := Module.Finite.of_basis (bladeBasis Q D.b)
  have e : a.val * star a.val = 1 := by
    have hi : Function.Injective (LinearMap.mulLeft K a.val) := by
      intro x y he
      change a.val * x = a.val * y at he
      simpa only [← mul_assoc,hn,one_mul] using congrArg (star a.val * ·) he
    obtain ⟨y,hy⟩ := (LinearMap.injective_iff_surjective.mp hi) 1
    change a.val * y = 1 at hy
    rw [show star a.val = y by rw [← mul_one (star _),← hy,← mul_assoc,hn,one_mul],hy]
  let u : (CliffordAlgebra Q)ˣ := ⟨_,_,e,hn⟩
  exact spinGroup.mem_iff.mpr ⟨(pinGroup.units_mem_iff (x := u)).mpr
    ⟨fiveLipschitz D u a.property (fiveNormal D P hp u a rfl t),hn,e⟩,a.property⟩

end KugaSatakeCliffordLifting

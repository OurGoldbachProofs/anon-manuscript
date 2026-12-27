import KugaSatakeCliffordLifting.KscReflections

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace KugaSatakeCliffordLifting

open CliffordAlgebra
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {Q : QuadraticForm K V} {R : QuadraticForm K W}
variable [CharZero K]

omit [CharZero K] in
theorem scalarLipschitz (E : Orthogonal Q 7) (u : (CliffordAlgebra Q)ˣ)
    (r : K) (hu : u.val = algebraMap K _ r) : u ∈ lipschitzGroup Q := by
  let v := vu _ (E.regular 0)
  have h : u*v ∈ lipschitzGroup Q := by
    apply Subgroup.subset_closure
    refine ⟨r • E.b 0, ?_⟩
    rw [Units.val_mul,hu,map_smul,Algebra.smul_def]
    rfl
  simpa [v] using (lipschitzGroup Q).mul_mem h ((lipschitzGroup Q).inv_mem (vectorIn _ (E.regular 0)))

theorem normalizeBasis (E : Orthogonal Q 7) (u : (CliffordAlgebra Q)ˣ) (hu : normalizes u)
    (S : Finset (Fin 8)) :
    ∃ g ∈ lipschitzGroup Q, ∀ j ∈ S, (g*u).val * ι Q (E.b j) = ι Q (E.b j) * (g*u).val := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,one_mem _,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨g,hg,eq⟩ := ih
    obtain ⟨z,hz,e⟩ := alignStep E _ (normalProduct _ _ hg hu) s i hi eq
    exact ⟨z*g,mul_mem hz hg,by rw [mul_assoc]; exact e⟩

theorem normalizerLipschitz (E : Orthogonal Q 7) (u : (CliffordAlgebra Q)ˣ)
    (hu : normalizes u) : u ∈ lipschitzGroup Q := by
  let := eightAz E
  obtain ⟨g,hg,c⟩ := normalizeBasis E u hu Finset.univ
  have e (v) : (g*u).val * ι Q v = ι Q v * (g*u).val := by
    rw [← E.b.sum_repr v]
    simp only [map_sum,map_smul,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,
      fun i => c i (Finset.mem_univ i)]
  have hc : (g*u).val ∈ Subalgebra.center K (CliffordAlgebra Q) := by
    apply Subalgebra.mem_center_iff.mpr
    intro x
    induction x using CliffordAlgebra.left_induction with
    | algebraMap r => exact Algebra.commutes _ _
    | add x y hx hy => rw [add_mul,mul_add,hx,hy]
    | ι_mul x v hx => rw [mul_assoc,hx,← mul_assoc,← e,mul_assoc]
  obtain ⟨r,hr⟩ := Algebra.mem_bot.mp (Algebra.IsCentral.out hc)
  have hm := scalarLipschitz E (g*u) r hr.symm
  simpa using (lipschitzGroup Q).mul_mem ((lipschitzGroup Q).inv_mem hg) hm

theorem spinCriterion (E : Orthogonal Q 7) (a : even Q) (hn : normElement a.val = 1)
    (hp : ∀ v, ∃ w, a.val * ι Q v = ι Q w * a.val) : a.val ∈ spinGroup Q := by
  let := eightAz E
  have h : star a.val * a.val = 1 := by
    rw [star_def,involute_eq_of_mem_even a.property]
    exact hn
  have e : a.val * star a.val = 1  := by
    have hi : Function.Injective (LinearMap.mulLeft K a.val) := by
      intro x y he
      change a.val * x = a.val * y at he
      simpa only [← mul_assoc,h,one_mul] using congrArg (star a.val * ·) he
    obtain ⟨y,hy⟩ := (LinearMap.injective_iff_surjective.mp hi) 1
    change a.val * y = 1 at hy
    rw [show star a.val = y by rw [← mul_one (star _),← hy,← mul_assoc,h,one_mul],hy]
  let u : (CliffordAlgebra Q)ˣ := ⟨a.val, star a.val,e,h⟩
  exact spinGroup.mem_iff.mpr ⟨(pinGroup.units_mem_iff (x := u)).mpr
    ⟨normalizerLipschitz E u hp,h,e⟩,a.property⟩

end KugaSatakeCliffordLifting

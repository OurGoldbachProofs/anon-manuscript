import LabuteMildnessAndTameGaloisSystems.LmtNormOperator

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

inductive FiniteResolution (R : Type) [Ring R] :
    (M : Type) → [AddCommGroup M] → [Module R M] → Prop
  | stop (M : Type) [AddCommGroup M] [Module R M] (hp : Module.Projective R M) :
      FiniteResolution R M
  | step {M P : Type} [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
      (f : P →ₗ[R] M) (onto : Function.Surjective f) (hp : Module.Projective R P)
      (tail : FiniteResolution R f.ker) : FiniteResolution R M

theorem norm_descent {R M P : Type} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup P] [Module R P] (f : P →ₗ[R] M) (hf : Function.Surjective f)
    (t : R) (ht : t*t=1) (hP : FixedAreNorms t P) (hK : FixedAreNorms t f.ker)
    (htwo : (1:R)+1=0) : FixedAreNorms t M := by
  intro x hx
  obtain ⟨y,rfl⟩ := hf x
  let z : f.ker := ⟨y+t • y,by rw [LinearMap.mem_ker,map_add,map_smul,hx,← one_smul R (f y),← add_smul,htwo,zero_smul]⟩
  have hz : t • z = z := by
    apply Subtype.ext
    change t • (y+t • y) = y+t • y
    rw [smul_add,smul_smul,ht,one_smul,add_comm]
  obtain ⟨u,hu⟩ := hK z hz
  have he : u.val + t • u.val = y + t • y := congrArg Subtype.val hu
  have hfy : t • (y - u.val) = -(y-u.val) := by
    rw [smul_sub,neg_sub,sub_eq_sub_iff_add_eq_add]
    rw [add_comm,← he,add_comm]
  have hn : t • (y - u.val) = y - u.val := by
    rw [hfy]
    exact neg_eq_of_add_eq_zero_left (by rw [← one_smul R (y-u.val),← add_smul,htwo,zero_smul])
  obtain ⟨w,hw⟩ := hP _ hn
  exact ⟨f w,by rw [← map_smul,← map_add,hw,map_sub,LinearMap.mem_ker.mp u.property,sub_zero]⟩

end LabuteMildnessAndTameGaloisSystems

end

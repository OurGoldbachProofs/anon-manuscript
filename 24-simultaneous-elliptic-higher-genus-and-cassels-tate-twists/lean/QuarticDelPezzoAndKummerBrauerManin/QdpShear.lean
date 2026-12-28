module
public import QuarticDelPezzoAndKummerBrauerManin.QdpSigned

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

variable {R V : Type} [Field R] [AddCommGroup V] [Module R V]

def shear (l : V →ₗ[R] R) (v : V) (c : R) : V →ₗ[R] V where
  toFun x := x + (c * l x) • v
  map_add' x y := by simp [mul_add,add_smul,add_add_add_comm]
  map_smul' d x := by simp [smul_add,smul_smul,mul_left_comm]

theorem shear_inverse (l : V →ₗ[R] R) (v : V) (c : R) (hc : 1+c*l v ≠ 0) (x : V) :
    shear l v c (x - (c*l x / (1+c*l v)) • v) = x := by
  let k := c*l x / (1+c*l v)
  have e : c * (l x - k*l v) = k := by
    unfold k
    field_simp
    ring
  change x - k • v + (c * l (x - k • v)) • v = x
  rw [map_sub,map_smul,smul_eq_mul,e,sub_add_cancel]

theorem shear_onto (l : V →ₗ[R] R) (v : V) (c : R) (hc : 1+c*l v ≠ 0) :
    Function.Surjective (shear l v c) :=
  fun x => ⟨_,shear_inverse l v c hc x⟩

theorem shear_injective (l : V →ₗ[R] R) (v : V) (c : R) (hc : 1+c*l v ≠ 0) :
    Function.Injective (shear l v c) := by
  intro x y h
  have e (z : V) : l (shear l v c z) = (1+c*l v) * l z := by
    change l (z + (c * l z) • v) = _
    rw [map_add,map_smul,smul_eq_mul]
    ring
  have ht := congrArg l h
  rw [e,e] at ht
  have he := mul_left_cancel₀ hc ht
  change x + (c*l x) • v = y + (c*l y) • v at h
  rw [he] at h
  exact add_right_cancel h

end Qdp

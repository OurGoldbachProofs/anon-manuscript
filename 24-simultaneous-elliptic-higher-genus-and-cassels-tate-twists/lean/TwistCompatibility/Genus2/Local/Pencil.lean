import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

noncomputable section
namespace TwistCompatibility.Genus2.Local.Pencil
variable {K V : Type} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]

def update (N : Module.End K V) (z : K) := z • LinearMap.id + z^2 • N
def line (N : Module.End K V) (z : K) := LinearMap.id + z • N
def graph (A N : Module.End K V) (z : K) := A + update N z

omit [CharP K 2] in
theorem update_apply (N : Module.End K V) (z : K) (x : V) :
    update N z x = z • x + z^2 • N x := rfl

omit [CharP K 2] in
theorem line_apply (N : Module.End K V) (z : K) (x : V) :
    line N z x = x + z • N x := rfl

omit [CharP K 2] in
theorem factor (N : Module.End K V) (z : K) (x : V) :
    update N z x = z • line N z x := by
  rw [update_apply,line_apply,smul_add,smul_smul,sq]

theorem involution {N : Module.End K V} (hn : N ^ 2 = 0) (z : K) :
    Function.Involutive (line N z) := by
  intro x
  have h : N (N x) = 0 := DFunLike.congr_fun (show N*N = 0 by rwa [← sq]) x
  rw [line_apply,line_apply,map_add,map_smul,h,smul_zero,add_zero,add_assoc,
    ← add_smul,CharTwo.add_self_eq_zero,zero_smul,add_zero]

theorem change_of_frame (N : Module.End K V) (z : K) :
    (1+z) • (1 : Module.End K V) + z • (1+N) = line N z := by
  rw [smul_add,← add_assoc,← add_smul,add_assoc,CharTwo.add_self_eq_zero,add_zero,one_smul]
  rfl

theorem pencil_identity {N : Module.End K V} (hn : N ^ 2 = 0) (z : K) :
    (z • (1 : Module.End K V) + z^2 • N) * ((1+z) • (1 : Module.End K V) + z • (1+N)) =
      z • (1 : Module.End K V) := by
  rw [change_of_frame]
  ext x
  change update N z (line N z x) = z • x
  rw [factor,involution hn z x]

theorem difference (A N : Module.End K V) (z w : K) :
    graph A N z - graph A N w = update N (z-w) := by
  have hs : (z-w)^2 = z^2-w^2 := by
    rw [CharTwo.sub_eq_add,CharTwo.sub_eq_add,add_sq,show (2 : K) = 0 from CharTwo.two_eq_zero]
    ring
  ext x
  simp only [graph,LinearMap.sub_apply,LinearMap.add_apply,update_apply,hs,sub_smul]
  abel

theorem invertible_difference (A : Module.End K V) {N : Module.End K V} (hn : N^2 = 0)
    {z w : K} (h : z ≠ w) : Function.Bijective (graph A N z - graph A N w) := by
  rw [difference]
  have ht := sub_ne_zero.mpr h
  have hcomp : ⇑(update N (z-w)) = (fun x : V => (z-w) • x) ∘ line N (z-w) :=
    funext (factor _ _)
  rw [hcomp]
  exact (show Function.Bijective (fun x : V => (z-w) • x) from
    ⟨fun _ _ hxy => (smul_right_injective V ht) hxy,
      fun x => ⟨(z-w)⁻¹ • x,smul_inv_smul₀ ht x⟩⟩).comp (involution hn _).bijective

def odd (J : LinearMap.BilinForm K V) (ε : K) (x y : V × V) :=
  J x.1 y.2 + J x.2 y.1 + ε * J x.1 y.1

omit [CharP K 2] in
theorem restriction (J : LinearMap.BilinForm K V) (ε : K) (A N : Module.End K V)
    (z : K) (x y : V) :
    odd J ε (x,graph A N z x) (y,graph A N z y) =
      odd J ε (x,A x) (y,A y) + z * (J x y + J x y) + z^2 * (J x (N y) + J (N x) y) := by
  simp only [odd,graph,LinearMap.add_apply,update_apply,map_add,map_smul,
    LinearMap.smul_apply,smul_eq_mul]
  ring

theorem isotropic (J : LinearMap.BilinForm K V) (ε : K) {A N : Module.End K V}
    (hA : ∀ x y, odd J ε (x,A x) (y,A y) = 0)
    (hN : ∀ x y, J x (N y) = J (N x) y) (z : K) (x y : V) :
    odd J ε (x,graph A N z x) (y,graph A N z y) = 0 := by
  rw [restriction,hA,hN,CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero,
    mul_zero,mul_zero,zero_add,add_zero]

end TwistCompatibility.Genus2.Local.Pencil

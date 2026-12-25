import Mathlib
import Char2Symplectic.DirectedQuartic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Network
variable {K V ι : Type} [Field K] [AddCommGroup V] [Module K V]

theorem flagInjective [FiniteDimensional K V]
    (B N : Module.End K V) (U : Submodule K V)
    (hb : ∀ x ∈ U, B x ∈ U) (hr : ∀ x, N x ∈ U) (hz : ∀ x ∈ U, N x = 0)
    (hi : Function.Injective B) (a : K) : Function.Injective (B + a • N) := by
  have hpre (x : V) (hx : B x ∈ U) : x ∈ U := by
    let f : Module.End K U := B.restrict hb
    have hf : Function.Injective f := fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h))
    obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective hf (⟨B x,hx⟩ : U)
    have he : y.val = x := hi (congrArg Subtype.val hy)
    rw [← he]
    exact y.property
  intro x y he
  change B x + a • N x = B y + a • N y at he
  have e : B (x-y) = a • N y - a • N x := by
    rw [map_sub,sub_eq_sub_iff_add_eq_add,he,add_comm]
  have h : x-y ∈ U := hpre _ (e.symm ▸ U.sub_mem (U.smul_mem a (hr y)) (U.smul_mem a (hr x)))
  have nn := hz _ h
  rw [map_sub,sub_eq_zero] at nn
  rw [nn] at he
  exact hi (add_right_cancel he)

variable [FiniteDimensional K V] [Fintype K]

theorem shiftInjective (B : Module.End K V) (hk : Module.finrank K V < Fintype.card K) :
    ∃ t : K, Function.Injective (B + t • (LinearMap.id : Module.End K V) : Module.End K V) := by
  by_contra! h
  apply B.charpoly_monic.ne_zero
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun x : K => -x)
    neg_injective _ (B.charpoly_natDegree.trans_lt hk)
  intro t
  obtain ⟨x,y,he,hn⟩ := Function.not_injective_iff.mp (h t)
  change B x + t • x = B y + t • y at he
  apply (Module.End.hasEigenvalue_iff_isRoot_charpoly B (-t)).mp
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := x-y)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, sub_ne_zero.mpr hn⟩
  rw [map_sub,neg_smul,smul_sub,neg_sub,sub_eq_sub_iff_add_eq_add,he,add_comm]

variable [Fintype ι]

def background (W : ι → ι → K) (L : ι → Module.End K V) : Module.End K (ι → V) where
  toFun x i := L i (x i) + ∑ j, W i j • x j
  map_add' x y := by
    funext i
    simp only [Pi.add_apply,map_add,smul_add,Finset.sum_add_distrib]
    abel
  map_smul' a x := by
    funext i
    simp only [Pi.smul_apply,map_smul,RingHom.id_apply,smul_add,Finset.smul_sum]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => smul_comm _ _ _)

def tails (J : LinearMap.BilinForm K V) (v : ι → V) : Module.End K (ι → V) where
  toFun x i := J (v i) (x i) • v i
  map_add' x y := by funext i; simp [add_smul]
  map_smul' a x := by funext i; simp [mul_smul]

theorem commonFlag (W : ι → ι → K) (L : ι → Module.End K V)
    (J : LinearMap.BilinForm K V) (v : ι → V) (U : Submodule K V)
    (hv : ∀ i, v i ∈ U) (ho : ∀ i x, x ∈ U → J (v i) x = 0)
    (hs : ∀ i x, x ∈ U → L i x ∈ U) (hk : Module.finrank K (ι → V) < Fintype.card K) :
    ∃ t : K, ∀ a : K, Function.Injective (background W L + t • (LinearMap.id : Module.End K (ι → V)) + a • tails J v : Module.End K (ι → V)) := by
  obtain ⟨t,ht⟩ := shiftInjective (background W L) hk
  let P : Submodule K (ι → V) := Submodule.pi Set.univ fun _ => U
  refine ⟨t,fun a => flagInjective _ _ P ?_ ?_ ?_ ht a⟩
  · intro x hx i _
    exact U.add_mem (U.add_mem (hs i _ (hx i (Set.mem_univ i)))
      (U.sum_mem fun j _ => U.smul_mem _ (hx j (Set.mem_univ j))))
      (U.smul_mem t (hx i (Set.mem_univ i)))
  · intro x i _
    exact U.smul_mem _ (hv i)
  · intro x hx
    funext i
    change J (v i) (x i) • v i = 0
    rw [ho i _ (hx i (Set.mem_univ i)),zero_smul]

end Char2Symplectic.Network

module
public import CubicTwistsAndSumOfTwoCubes.CtcBlocks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CubicTwistsAndSumOfTwoCubes

open AddCommGroup

abbrev Pair3 := ZMod 3 × ZMod 3
abbrev Pair9 := ZMod 9 × ZMod 9

def plane : Form Pair3 where
  toFun x := { toFun y := x.1*y.2 - x.2*y.1
               map_zero' := by simp
               map_add' := by intros; simp; ring }
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp; ring

def up9 : ZMod 3 →+ ZMod 9 where
  toFun x := 3*(x.val : ZMod 9)
  map_zero' := by decide
  map_add' := by decide

def embed9 : Pair3 →+ Pair9 := up9.prodMap up9

lemma size_zero_ker {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (hi : Function.Injective f) : Nat.card f.ker = 1 := by
  rw [AddMonoidHom.ker_eq_bot f hi, AddSubgroup.card_bot]

lemma embed_injective : Function.Injective embed9 := by
  unfold Function.Injective
  decide +kernel

def nineData : DescentData3 Pair3 Pair9 0 where
  kummer := embed9
  image := by decide +kernel
  size := size_zero_ker embed9 embed_injective
  ct := 0
  alternating := by intros; rfl
  vanishes := by intros; rfl

def threeData : DescentData3 Pair3 Pair3 0 where
  kummer := AddMonoidHom.id _
  image := by decide +kernel
  size := size_zero_ker _ Function.injective_id
  ct := plane
  alternating := by decide +kernel
  vanishes := by
    intro v a h
    have ha : ∀ x : Pair3, (3:ℕ) • x = 0 := by decide
    rw [ha] at h
    change v = 0 at h
    rw [h,map_zero]

theorem dimension_does_not_exclude_nine :
    Nat.card threeData.kummer.ker = Nat.card nineData.kummer.ker ∧
    Nat.card (killed Pair3) = 9 ∧ Nat.card (killed Pair9) = 9 ∧
    primaryComponent Pair3 3 = killed Pair3 ∧
    primaryComponent Pair9 3 ≠ killed Pair9 ∧
    (∃ a : Pair9, (9:ℕ) • a = 0 ∧ (3:ℕ) • a ≠ 0) := by
  have h3 : Nat.card Pair3 = 9 := by rw [Pair3,Nat.card_prod,Nat.card_zmod]
  have hc (A : Type) [AddCommGroup A] (D : DescentData3 Pair3 A 0) :
      Nat.card (killed A) = 9 := by simpa [h3] using (card_kummer D).symm
  refine ⟨threeData.size.trans nineData.size.symm, hc _ threeData,hc _ nineData,?_,?_,
    ⟨(1,0),by decide⟩⟩
  · ext a
    rw [mem_primaryComponent]
    have h : (3:ℕ) • a = 0 := (show ∀ b : Pair3, (3:ℕ) • b = 0 by decide) a
    exact iff_of_true ⟨1,by rw [pow_one,h]⟩ h
  · intro e
    have h : ((1,0) : Pair9) ∈ primaryComponent Pair9 3 := mem_primaryComponent.mpr
      ⟨2,by decide⟩
    rw [e] at h
    exact (by decide : (3:ℕ) • ((1,0) : Pair9) ≠ 0) h

end CubicTwistsAndSumOfTwoCubes

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace TensorRigidity.Binary

open Equiv Finset Matrix
open scoped Classical

variable {G J m α : Type} [Group G]

theorem bit (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

theorem orbit_sum [MulAction G α] [Fintype α] (hG : IsPGroup 2 G)
    (f : α → ZMod 2) (hf : ∀ g : G, ∀ a, f (g • a) = f a) :
    ∑ a, f a = ∑ a ∈ univ.filter (fun a => ∀ g : G, g • a = a), f a := by
  let β := {a // f a = 1}
  let _ : MulAction G β := {
    smul := fun g a => ⟨g • a.val, (hf _ _).trans a.property⟩
    one_smul := fun a => Subtype.ext (one_smul _ a.val)
    mul_smul := fun g h a => Subtype.ext (mul_smul g h a.val) }
  let F := fun a : α => ∀ g : G, g • a = a
  let e : MulAction.fixedPoints G β ≃ {a // F a ∧ f a = 1} := {
    toFun := fun a => ⟨a.val.val, fun g => congrArg Subtype.val
      (MulAction.mem_fixedPoints.mp a.property g), a.val.property⟩
    invFun := fun a => ⟨⟨a.val,a.property.2⟩, MulAction.mem_fixedPoints.mpr fun g =>
      Subtype.ext (a.property.1 g)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have hc := hG.card_modEq_card_fixedPoints β
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← ZMod.natCast_eq_natCast_iff] at hc
  have hs (s : Finset α) : ∑ i ∈ s, f i = ((s.filter (fun i => f i = 1)).card : ZMod 2) := by
    rw [← sum_boole]
    apply sum_congr rfl
    intro i _
    rcases bit (f i) with h|h <;> simp [h]
  rw [hs, hs, filter_filter]
  simpa only [β, F, Fintype.card_subtype] using hc

variable [MulAction G (Option J)]

def col (a : J → Perm m) (k : Option J) : Perm m := k.elim 1 a

def shift (g : G) (a : J → Perm m) (j : J) : Perm m :=
  col a (g⁻¹ • some j) * (col a (g⁻¹ • none))⁻¹

theorem shift_col (g : G) (a : J → Perm m) (k : Option J) :
    col (shift g a) k = col a (g⁻¹ • k) * (col a (g⁻¹ • none))⁻¹ := by
  cases k with
  | none => exact (mul_inv_cancel _).symm
  | some => rfl

@[instance_reducible] def action (G J m : Type) [Group G] [MulAction G (Option J)] :
    MulAction G (J → Perm m) where
  smul := shift
  one_smul a := by
    change shift (1 : G) a = a
    funext j
    simp [shift, col]
  mul_smul g h a := by
    change shift (g * h) a = shift g (shift h a)
    funext j
    rw [shift, shift, shift_col, shift_col, _root_.mul_inv_rev]
    simp only [mul_smul]
    group

def entry (T : (Option J → α) → ZMod 2) (b : m → α)
    (a : J → Perm m) (i : m) := T (fun k => b (col a k i))

def Invariant (G : Type) [Group G] [MulAction G (Option J)]
    (T : (Option J → α) → ZMod 2) : Prop :=
  ∀ (g : G) w, T (fun k => w (g • k)) = T w

theorem shift_entry (g : G) {T : (Option J → α) → ZMod 2} (h : Invariant G T)
    (b : m → α) (a : J → Perm m) (i : m) :
    entry T b (shift g a) (col a (g⁻¹ • none) i) = entry T b a i := by
  unfold entry
  simp only [shift_col, Perm.mul_apply, Perm.inv_def, symm_apply_apply]
  exact h g⁻¹ (fun k => b (col a k i))

theorem fixed_repeat (G : Type) [Group G]
    [MulAction G (Option J)] [MulAction.IsPretransitive G (Option J)]
    (a : J → Perm m) (ha : ∀ g : G, shift g a = a) (hne : a ≠ 1) :
    ∃ i j : m, i ≠ j ∧ ∀ T : (Option J → α) → ZMod 2, Invariant G T →
      ∀ b : m → α, entry T b a i = entry T b a j := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hne
  have hex : ∃ i, a k i ≠ i := by
    by_contra! hh
    exact hk (Equiv.ext hh)
  obtain ⟨i,hi⟩ := hex
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G none (some k)
  refine ⟨a k i,i,hi,fun T h b => ?_⟩
  have e := shift_entry g⁻¹ h b a i
  rw [ha, inv_inv, hg] at e
  exact e

def flat (T : (Option J → α) → ZMod 2) : Matrix α (J → α) (ZMod 2) :=
  Matrix.of fun i w => T (fun k => k.elim i w)

variable [Fintype J] [Fintype m] [Fintype α] [DecidableEq J] [DecidableEq m]

theorem singular_sum {M : Matrix m m (ZMod 2)} (h : M.rank < Fintype.card m) :
    ∑ σ : Perm m, ∏ i, M (σ i) i = 0 := by
  have hz : M.det = 0 := by
    by_contra hn
    exact (ne_of_lt h) (rank_of_det_ne_zero hn)
  rw [Matrix.det_apply'] at hz
  refine Eq.trans ?_ hz
  apply sum_congr rfl
  intro σ _
  rcases Int.units_eq_one_or (Perm.sign σ) with e|e <;> simp [e, show (-1 : ZMod 2) = 1 by decide]

theorem array_zero [MulAction.IsPretransitive G (Option J)]
    (j : J) {T : (Option J → α) → ZMod 2} (h : Invariant G T)
    (hr : (flat T).rank < Fintype.card m) (b : m → α) :
    ∑ a : J → Perm m, ∏ i, entry T b a i = 0 := by
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G none (some j)
  let e := Equiv.piSplitAt j (fun _ : J => Perm m)
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  apply sum_eq_zero
  intro v _
  let a := fun σ => e.symm (σ,v)
  let c := fun (i : m) (k : J) => b (col (a 1) (g • some k) i)
  have eq (σ : Perm m) (i : m) :
      entry T b (a σ) i = (flat T).submatrix b c (σ i) i := by
    unfold entry
    rw [← h g]
    apply congrArg T
    funext k
    cases k with
    | none => simp [hg, col, a, e, Equiv.piSplitAt]
    | some k =>
      have hn : g • some k ≠ some j := hg ▸ (MulAction.injective g).ne (by simp)
      change b (col (a σ) (g • some k) i) = c i k
      unfold c
      cases hk : g • some k with
      | none => rfl
      | some l =>
        rw [hk] at hn
        simp [col, a, e, Equiv.piSplitAt, show l ≠ j by simpa using hn]
  refine Eq.trans ?_ (singular_sum (lt_of_le_of_lt ((flat T).rank_submatrix_le b c) hr))
  exact sum_congr rfl fun σ _ => prod_congr rfl fun i _ => eq σ i

end TensorRigidity.Binary

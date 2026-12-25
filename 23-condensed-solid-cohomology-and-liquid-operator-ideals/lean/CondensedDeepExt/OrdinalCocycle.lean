import CondensedDeepExt.OrdinalCoherence
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The finite-support inverse system, with a nonzero class in the Roos complex. -/
noncomputable section
open Set
namespace CondensedDeepExt.OrdinalTower

abbrev A (a : Stage) := Iio a →₀ ℤ

def inc {a b : Stage} (h : a ≤ b) : Iio a ↪ Iio b where
  toFun x := ⟨x.val, lt_of_lt_of_le x.2 h⟩
  inj' := fun _ _ h' => Subtype.ext (congrArg (fun u : Iio b => u.val) h')

def res {a b : Stage} (h : a ≤ b) : A b →+ A a where
  toFun f := Finsupp.comapDomain (inc h) f (inc h).injective.injOn
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl

lemma res_apply {a b : Stage} (h : a ≤ b) (f : A b) (x : Iio a) :
    res h f x = f (inc h x) := rfl

lemma res_self {a : Stage} (f : A a) : res le_rfl f = f := by ext; rfl

lemma res_trans {a b c : Stage} (h : a ≤ b) (k : b ≤ c) (f : A c) :
    res h (res k f) = res (h.trans k) f := by ext; rfl

theorem res_surjective {a b : Stage} (h : a ≤ b) : Function.Surjective (res h) := by
  intro f
  refine ⟨Finsupp.embDomain (inc h) f, ?_⟩
  ext x
  exact Finsupp.embDomain_apply_self (inc h) f x

lemma diff_finite {a b : Stage} (h : a ≤ b) :
    (Function.support (fun x : Iio a => (level a x.val : ℤ) - level b x.val)).Finite := by
  rcases h.eq_or_lt with he | hl
  · subst b
    simp
  · refine ((coherent b a hl).preimage Subtype.val_injective.injOn).subset ?_
    intro x hx
    exact ⟨lt_trans x.2 hl, x.2, fun he =>
      hx (sub_eq_zero.mpr (congrArg Nat.cast he.symm))⟩

def diff {a b : Stage} (h : a ≤ b) : A a :=
  Finsupp.ofSupportFinite _ (diff_finite h)

lemma diff_apply {a b : Stage} (h : a ≤ b) (x : Iio a) :
    diff h x = (level a x.val : ℤ) - level b x.val := rfl

lemma diff_self (a : Stage) : diff (le_refl a) = 0 := by
  ext
  simp [diff_apply]

lemma diff_trans {a b c : Stage} (h : a ≤ b) (k : b ≤ c) :
    diff h + res h (diff k) = diff (h.trans k) := by
  ext x
  rw [Finsupp.add_apply, res_apply, diff_apply, diff_apply, diff_apply]
  exact sub_add_sub_cancel _ _ _

lemma next_exists (x : Stage) : ∃ a : Stage, x < a :=
  ⟨⟨Order.succ x.val, (Cardinal.isSuccLimit_omega 1).succ_lt x.2⟩,
    show x.val < Order.succ x.val from Order.lt_succ _⟩

theorem no_section (f : ∀ a : Stage, A a)
    (hf : ∀ (a b : Stage) (h : a ≤ b), f a = res h (f b) + diff h) : False := by
  choose next hn using next_exists
  let g (x : Stage) := (level (next x) x : ℤ) - f (next x) ⟨x, hn x⟩
  have same (a b : Stage) (h : a ≤ b) (x : Stage) (xa : x < a) (xb : x < b) :
      (level a x : ℤ) - f a ⟨x, xa⟩ = (level b x : ℤ) - f b ⟨x, xb⟩ := by
    rw [hf a b h, Finsupp.add_apply, res_apply, diff_apply]
    change (level a x : ℤ) - (f b ⟨x, xb⟩ + ((level a x : ℤ) - level b x)) = _
    omega
  apply no_uniformization g
  intro a
  refine ((f a).support.finite_toSet.image Subtype.val).subset ?_
  rintro x ⟨xa, hx⟩
  refine ⟨⟨x, xa⟩, Finsupp.mem_support_iff.mpr ?_, rfl⟩
  intro hz
  apply hx
  have eq : g x = (level a x : ℤ) - f a ⟨x, xa⟩ := by
    rcases le_total (next x) a with h | h
    · exact same _ _ h x (hn x) xa
    · exact (same _ _ h x xa (hn x)).symm
  exact eq.trans (by rw [hz, sub_zero])

abbrev OneCochains := ∀ (a b : Stage), PLift (a ≤ b) → A a

def cocycles : AddSubgroup OneCochains where
  carrier := {z | ∀ (a b c : Stage) (h : a ≤ b) (k : b ≤ c),
    z a b ⟨h⟩ + res h (z b c ⟨k⟩) = z a c ⟨h.trans k⟩}
  zero_mem' := by
    intro a b c h k
    simp
  add_mem' := by
    intro z w hz hw a b c h k
    simp only [Pi.add_apply, map_add]
    rw [add_add_add_comm, hz a b c h k, hw a b c h k]
  neg_mem' := by
    intro z hz a b c h k
    simp only [Pi.neg_apply, map_neg, ← neg_add, hz a b c h k]

def coboundary : (∀ a : Stage, A a) →+ cocycles where
  toFun f := ⟨fun a b h => f a - res h.down (f b), by
    intro a b c h k
    rw [map_sub, res_trans, sub_add_sub_cancel]⟩
  map_zero' := by
    apply Subtype.ext
    funext a b h
    change (0 : A a) - res h.down 0 = 0
    simp
  map_add' f g := by
    apply Subtype.ext
    funext a b h
    change f a + g a - res h.down (f b + g b) =
      f a - res h.down (f b) + (g a - res h.down (g b))
    rw [map_add, add_sub_add_comm]

def witness : cocycles := ⟨fun _ _ h => diff h.down, fun _ _ _ h k => diff_trans h k⟩

abbrev RoosH1 := cocycles ⧸ coboundary.range

theorem class_ne_zero : (witness : RoosH1) ≠ 0 := by
  intro h
  obtain ⟨f, hf⟩ := (QuotientAddGroup.eq_zero_iff witness).mp h
  refine no_section f (fun a b hab => ?_)
  have eq : f a - res hab (f b) = diff hab :=
    congrArg (fun z : cocycles => z.val a b ⟨hab⟩) hf
  rw [add_comm, ← eq, sub_add_cancel]

theorem roos_nontrivial : Nontrivial RoosH1 := ⟨_, _, class_ne_zero⟩

end CondensedDeepExt.OrdinalTower

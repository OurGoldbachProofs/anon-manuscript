import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat

/-!
A coherent family of maps on the countable ordinals. Each map has finite
sublevel sets. This weaker property than injectivity makes it possible to
treat limit stages and successor stages by the same recursion.
-/
noncomputable section
open Ordinal Cardinal Set
namespace CondensedDeepExt.OrdinalTower

abbrev Stage := Set.Iio (ω₁ : Ordinal.{0})

lemma initial_countable (a : Stage) : (Iio a).Countable :=
  (Cardinal.countable_Iio_of_lt_omega_one a.2).preimage Subtype.val_injective

lemma uncountable : ¬ (univ : Set Stage).Countable := by
  rw [← countable_coe_iff, ← Cardinal.mk_le_aleph0_iff]
  simp [Stage]

lemma countable_bounded {s : Set Stage} (h : s.Countable) :
    ∃ a : Stage, ∀ x ∈ s, x < a := by
  have := countable_coe_iff.mpr h
  let f : s → Ordinal.{0} := fun x => x.val.val
  have hb := Ordinal.iSup_lt_omega_one (f := f) (fun x => x.val.2)
  exact ⟨⟨Order.succ (⨆ x, f x), (isSuccLimit_omega 1).succ_lt hb⟩,
    fun x hx => show x.val < Order.succ (⨆ t, f t) from
      lt_of_le_of_lt (Ordinal.le_iSup f ⟨x, hx⟩) (Order.lt_succ _)⟩

lemma coding (a : Stage) : ∃ f : Iio a → ℕ, Function.Injective f := by
  have := countable_coe_iff.mpr (initial_countable a)
  exact Countable.exists_injective_nat _

def code (a : Stage) := (coding a).choose

lemma bounded_codes (a : Stage) (n : ℕ) : {y : Iio a | code a y ≤ n}.Finite :=
  (finite_Iic n).preimage (coding a).choose_spec.injOn

lemma select_exists (a : Stage) (x : Iio a) :
    ∃ y : Iio a, x ≤ y ∧ ∀ z : Iio a, x ≤ z → code a y ≤ code a z := by
  classical
  have h : ∃ n : ℕ, ∃ y : Iio a, x ≤ y ∧ code a y = n :=
    ⟨code a x, x, le_rfl, rfl⟩
  obtain ⟨y, xy, hy⟩ := Nat.find_spec h
  exact ⟨y, xy, fun z xz => hy.trans_le (Nat.find_min' h ⟨z, xz, rfl⟩)⟩

def selectStage (a : Stage) (x : Iio a) := (select_exists a x).choose

lemma select_le (a : Stage) (x : Iio a) : x ≤ selectStage a x :=
  (select_exists a x).choose_spec.1

lemma select_min (a : Stage) (x z : Iio a) (h : x ≤ z) :
    code a (selectStage a x) ≤ code a z :=
  (select_exists a x).choose_spec.2 z h

/-- At x < a, descend to the least *coded* earlier stage covering x weakly.
When the selected stage is x itself, its value at x is zero. -/
def level : Stage → Stage → ℕ :=
  wellFounded_lt.fix (C := fun _ : Stage => Stage → ℕ)
    (fun a prev x => if h : x < a then
      let y := selectStage a ⟨x, h⟩
      max (code a y) (prev y.val y.2 x)
    else 0)

lemma level_eq (a : Stage) (x : Iio a) :
    level a x.val = max (code a (selectStage a x)) (level (selectStage a x).val x.val) := by
  unfold level
  rw [WellFounded.fix_eq]
  exact dite_eq_left x.2

lemma stageWF : WellFounded (fun x y : Stage => x < y) := wellFounded_lt

lemma finite_level (a : Stage) (n : ℕ) :
    {x : Stage | x < a ∧ level a x ≤ n}.Finite := by
  induction a using stageWF.induction with
  | h a ih =>
    let parts := fun y : Iio a =>
      insert y.val {x : Stage | x < y.val ∧ level y.val x ≤ n}
    refine ((bounded_codes a n).biUnion (t := parts) (fun y _ =>
      (ih y.val y.2).insert _)).subset ?_
    rintro x ⟨hx, hxn⟩
    let u : Iio a := ⟨x, hx⟩
    let y := selectStage a u
    have hu : code a y ≤ n ∧ level y.val x ≤ n :=
      max_le_iff.mp ((level_eq a u).symm.trans_le hxn)
    refine mem_biUnion (x := y) hu.1 ?_
    rcases (show x ≤ y.val from select_le a u).eq_or_lt with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hu.2⟩

def disagree (a b : Stage) := {x : Stage | x < a ∧ x < b ∧ level a x ≠ level b x}

lemma disagree_comm (a b : Stage) : disagree a b = disagree b a := by
  ext x
  simp only [disagree, mem_ofPred_eq]
  exact ⟨fun h => ⟨h.2.1, h.1, h.2.2.symm⟩, fun h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩

lemma coherent (a : Stage) : ∀ b : Stage, b < a → (disagree a b).Finite := by
  induction a using stageWF.induction with
  | h a ih =>
    intro b hb
    let v : Iio a := ⟨b, hb⟩
    have old (y : Iio a) : (disagree y.val b).Finite := by
      rcases lt_trichotomy y.val b with h | h | h
      · rw [disagree_comm]
        exact ih b hb _ h
      · rw [h]
        simp [disagree]
      · exact ih y.val y.2 b h
    let parts := fun y : Iio a =>
      insert y.val ({x : Stage | x < y.val ∧ level y.val x ≤ code a y} ∪ disagree y.val b)
    refine ((bounded_codes a (code a v)).biUnion (t := parts)
      (fun y _ => ((finite_level y.val _).union (old y)).insert _)).subset ?_
    rintro x ⟨hx, hxb, hne⟩
    let u : Iio a := ⟨x, hx⟩
    let y := selectStage a u
    refine mem_biUnion (x := y) (select_min a u v (le_of_lt hxb)) ?_
    rcases (show x ≤ y.val from select_le a u).eq_or_lt with h | h
    · exact Or.inl h
    rcases le_total (level y.val x) (code a y) with low | high
    · exact Or.inr (Or.inl ⟨h, low⟩)
    · exact Or.inr (Or.inr ⟨h, hxb, fun he => hne
        ((level_eq a u).trans ((max_eq_right high).trans he))⟩)

/-- Every fiber of a uniformization would be finite, contradicting uncountability. -/
theorem no_uniformization (f : Stage → ℤ)
    (hf : ∀ a : Stage, {x : Stage | x < a ∧ f x ≠ (level a x : ℤ)}.Finite) : False := by
  have fibers (z : ℤ) : {x : Stage | f x = z}.Finite := by
    by_contra hi
    obtain ⟨s, hs, hc, hinf⟩ := Set.Infinite.exists_subset_countable_infinite hi
    obtain ⟨a, ha⟩ := countable_bounded hc
    apply hinf
    refine ((hf a).union (finite_level a z.toNat)).subset ?_
    intro x hx
    have hz : f x = z := hs hx
    by_cases h : f x = (level a x : ℤ)
    · exact Or.inr ⟨ha x hx, by rw [← hz, h, Int.toNat_natCast]⟩
    · exact Or.inl ⟨ha x hx, h⟩
  apply uncountable
  exact (countable_iUnion (fun z : ℤ => (fibers z).countable)).mono
    (fun x _ => mem_iUnion.mpr ⟨f x, rfl⟩)

end CondensedDeepExt.OrdinalTower

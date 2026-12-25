import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.SetTheory.Cardinal.Finite

namespace GraphMatroid
open Finset
abbrev Bit := ZMod 2
variable {I : Type*} [Fintype I] [DecidableEq I]

def moment (f : (I → Bit) → Bit) (s : Finset I) :=
  ∑ x, f x * ∏ i ∈ s, x i

theorem bitCases (x : Bit) : x = 0 ∨ x = 1 := by
  have : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  exact this x

theorem bitTest (x y : Bit) : x + (1 + y) = if x = y then 1 else 0 := by
  rcases bitCases x with h | h <;> rcases bitCases y with e | e <;>
    rw [h, e] <;> decide

theorem patternSum (f : (I → Bit) → Bit) (s : Finset I) (y : I → Bit) :
    (∑ x, f x * ∏ i ∈ s, (x i + (1 + y i))) =
    ∑ t ∈ s.powerset, moment f t * ∏ i ∈ s \ t, (1 + y i) := by
  simp_rw [prod_add _ (fun i => 1 + y i), mul_sum]
  rw [sum_comm]
  simp only [moment, sum_mul, mul_assoc]

theorem momentTest (f : (I → Bit) → Bit) :
    (∃ x, f x ≠ 0) ↔ ∃ s, moment f s ≠ 0 := by
  constructor
  · rintro ⟨y, hy⟩
    by_contra! hz
    have h := patternSum f univ y
    simp only [hz, zero_mul, sum_const_zero] at h
    rw [sum_eq_single y] at h
    · exact hy (by simpa [bitTest] using h)
    · intro x _ hxy
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
      rw [prod_eq_zero (mem_univ i) (by rw [bitTest, ite_eq_right hi]), mul_zero]
    · simp
  · rintro ⟨s, hs⟩
    obtain ⟨x, _, hx⟩ := exists_ne_zero_of_sum_ne_zero hs
    exact ⟨x, left_ne_zero_of_mul hx⟩

theorem minimumPatterns (f : (I → Bit) → Bit) (s : Finset I) (h : moment f s ≠ 0)
    (minimal : ∀ t ⊂ s, moment f t = 0) (y : I → Bit) :
    ∃ x, f x ≠ 0 ∧ ∀ i ∈ s, x i = y i := by
  have e := patternSum f s y
  rw [sum_eq_single s] at e
  · simp at e
    obtain ⟨x, _, hx⟩ := exists_ne_zero_of_sum_ne_zero (e.trans_ne h)
    refine ⟨x, left_ne_zero_of_mul hx, ?_⟩
    intro i hi
    by_contra hne
    exact (right_ne_zero_of_mul hx) (prod_eq_zero hi (by rw [bitTest, ite_eq_right hne]))
  · intro t ht hne
    rw [minimal t (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp ht, hne⟩), zero_mul]
  · simp

theorem minimumBound (f : (I → Bit) → Bit) (s : Finset I) (h : moment f s ≠ 0)
    (minimal : ∀ t ⊂ s, moment f t = 0) :
    2 ^ s.card ≤ Nat.card {x // f x ≠ 0} := by
  let restrict : {x // f x ≠ 0} → (s → Bit) := fun x i => x.val i
  have hf : Function.Surjective restrict := by
    intro y
    obtain ⟨x, hx, hy⟩ := minimumPatterns f s h minimal
      (fun i => if e : i ∈ s then y ⟨i, e⟩ else 0)
    exact ⟨⟨x, hx⟩, funext fun i => (hy i i.property).trans (dite_eq_left i.property)⟩
  have hc := Nat.card_le_card_of_surjective restrict hf
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := ↥s), Fintype.card_coe,
    show Nat.card Bit = 2 from Nat.card_zmod 2] at hc
  exact hc

variable {B : Type*} [AddCommGroup B] [DecidableEq B]
  (L : (I → Bit) →+ B) (b : B)

/-- The columns outside the pinned set are independent. -/
def rigid (s : Finset I) : Prop :=
  ∀ x, L x = 0 → (∀ i ∈ s, x i = 0) → x = 0

def pin (s : Finset I) (x : I → Bit) : Prop := L x = b ∧ ∀ i ∈ s, x i = 1

open scoped Classical in
noncomputable def uniquePin (s : Finset I) : Bit :=
  if rigid L s ∧ ∃ x, pin L b s x then 1 else 0

theorem products (x : I → Bit) (s : Finset I) :
    (∏ i ∈ s, x i) = if ∀ i ∈ s, x i = 1 then 1 else 0 := by
  split_ifs with h
  · exact prod_eq_one h
  · push Not at h
    obtain ⟨i, hi, he⟩ := h
    exact prod_eq_zero hi ((bitCases _).resolve_right he)

theorem countPin (s : Finset I) :
    (∑ x : I → Bit, if L x = b then ∏ i ∈ s, x i else 0) = uniquePin L b s := by
  classical
  by_cases hp : ∃ x, pin L b s x
  · obtain ⟨y, hy⟩ := hp
    by_cases hr : rigid L s
    · rw [uniquePin, ite_eq_left ⟨hr, y, hy⟩, sum_eq_single y]
      · rw [ite_eq_left hy.1, prod_eq_one hy.2]
      · intro x _ hxy
        rw [products]
        split_ifs with he hx
        · exact (hxy (sub_eq_zero.mp (hr (x-y) (by rw [map_sub, he, hy.1, sub_self])
            (fun i hi => by rw [Pi.sub_apply, hx i hi, hy.2 i hi, sub_self])))).elim
        all_goals rfl
      · simp
    · rw [uniquePin, ite_eq_right (fun he => hr he.1)]
      unfold rigid at hr
      push Not at hr
      obtain ⟨u, hu, hz, hn⟩ := hr
      apply sum_involution (fun x _ => x + u)
      · intro x _
        have h : (∏ i ∈ s, (x + u) i) = ∏ i ∈ s, x i :=
          prod_congr rfl fun i hi => by rw [Pi.add_apply, hz i hi, add_zero]
        rw [map_add, hu, add_zero, h, CharTwo.add_self_eq_zero]
      · exact fun _ _ _ he => hn (add_eq_left.mp he)
      · exact fun _ _ => mem_univ _
      · intro x _
        rw [add_assoc, show u + u = 0 by ext; simp [CharTwo.add_self_eq_zero], add_zero]
  · rw [uniquePin, ite_eq_right (fun he => hp he.2)]
    apply sum_eq_zero
    intro x _
    rw [products]
    split_ifs with he hx
    · exact (hp ⟨x, he, hx⟩).elim
    all_goals rfl

variable {W : Type*} [Fintype W] (supp : W → Finset I)

def filteredCount (x : I → Bit) : Bit :=
  if L x = b then ∑ w, ∏ i ∈ supp w, x i else 0

theorem unionBits (x : I → Bit) (s t : Finset I) :
    (∏ i ∈ s, x i) * (∏ i ∈ t, x i) = ∏ i ∈ s ∪ t, x i := by
  simp only [products]
  have he : (∀ i ∈ s ∪ t, x i = 1) ↔ (∀ i ∈ s, x i = 1) ∧ ∀ i ∈ t, x i = 1 := by
    simp [or_imp, forall_and]
  simp only [he]
  split_ifs <;> simp_all

theorem pinnedFormula (s : Finset I) :
    moment (filteredCount L b supp) s = ∑ w, uniquePin L b (supp w ∪ s) := by
  simp_rw [← countPin]
  rw [sum_comm (s := univ) (t := univ) (f := fun w (x : I → Bit) =>
    if L x = b then ∏ i ∈ supp w ∪ s, x i else 0)]
  apply sum_congr rfl
  intro x _
  by_cases hx : L x = b
  · simp only [filteredCount, hx, ↓reduceIte, sum_mul, unionBits]
  · simp [filteredCount, hx]

theorem parityCriterion :
    (∃ x, filteredCount L b supp x ≠ 0) ↔
      ∃ s, (∑ w, uniquePin L b (supp w ∪ s)) ≠ 0 := by
  simp_rw [momentTest, pinnedFormula]

def residual (u : Finset I) :=
  {x : I → Bit // L x = 0 ∧ ∀ i ∈ u, x i = 0}

omit [DecidableEq B] in
theorem pinRank (u s : Finset I) (hr : rigid L (u ∪ s)) :
    Nat.card (residual L u) ≤ 2 ^ s.card := by
  let r : residual L u → (s → Bit) := fun x i => x.val i.val
  have hi : Function.Injective r := by
    intro x y h
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply hr
    · rw [map_sub, x.property.1, y.property.1, sub_zero]
    intro i hmem
    rw [Pi.sub_apply, sub_eq_zero]
    rcases mem_union.mp hmem with a | a
    · rw [x.property.2 i a, y.property.2 i a]
    · exact congrFun h ⟨i, a⟩
  have hc := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := ↥s), Fintype.card_coe,
    show Nat.card Bit = 2 from Nat.card_zmod 2] at hc
  exact hc

theorem feasibleMultiplicity (h : ∃ x, filteredCount L b supp x ≠ 0) :
    ∃ w, (∃ x, pin L b (supp w) x) ∧
      Nat.card (residual L (supp w)) ≤ Nat.card {x // filteredCount L b supp x ≠ 0} := by
  classical
  let f := filteredCount L b supp
  let good := univ.filter (fun s => moment f s ≠ 0)
  have hn : good.Nonempty := by
    obtain ⟨s, hs⟩ := (momentTest _).mp h
    exact ⟨s, mem_filter.mpr ⟨mem_univ _, hs⟩⟩
  obtain ⟨s, hs, hm⟩ := exists_min_image good Finset.card hn
  have he := (mem_filter.mp hs).2
  have hz : ∀ t ⊂ s, moment f t = 0 := by
    intro t ht
    by_contra hne
    exact (card_lt_card ht).not_ge (hm t (mem_filter.mpr ⟨mem_univ _, hne⟩))
  have hb := minimumBound f s he hz
  change moment (filteredCount L b supp) s ≠ 0 at he
  rw [pinnedFormula] at he
  obtain ⟨w, _, hw⟩ := exists_ne_zero_of_sum_ne_zero he
  unfold uniquePin at hw
  split_ifs at hw with hc
  · obtain ⟨hr, x, hx, ha⟩ := hc
    exact ⟨w, ⟨x, hx, fun i hi => ha i (mem_union_left _ hi)⟩,
      (pinRank L _ s hr).trans hb⟩
  · exact (hw rfl).elim

end GraphMatroid

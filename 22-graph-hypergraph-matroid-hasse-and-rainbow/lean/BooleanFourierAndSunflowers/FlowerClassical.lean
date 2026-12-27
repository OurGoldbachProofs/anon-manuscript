module
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BooleanFourierAndSunflowers.Flower

open Finset
variable {α : Type*} [DecidableEq α]


/-- Every member has exactly the indicated number of points. -/
def Uniform (F : Finset (Finset α)) (w : ℕ) : Prop := ∀ A ∈ F, #A = w

def Sunflower (F : Finset (Finset α)) (r : ℕ) : Prop :=
  ∃ G ⊆ F, #G = r ∧ ∃ K, ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K

def Matching (G : Finset (Finset α)) : Prop :=
  ∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint A B

def star (F : Finset (Finset α)) (T : Finset α) :=
  F.filter (fun A => T ⊆ A)

def link (F : Finset (Finset α)) (T : Finset α) :=
  (star F T).image (fun A => A \ T)

def Spread (F : Finset (Finset α)) (κ : ℕ) : Prop :=
  ∀ T, κ ^ #T * #(star F T) ≤ #F

variable {F G : Finset (Finset α)} {w r : ℕ} {T : Finset α}

theorem of_matching (h : G ⊆ F) (hG : Matching G) (hn : r ≤ #G) : Sunflower F r := by
  obtain ⟨H, hH, hcard⟩ := exists_subset_card_eq hn
  exact ⟨H, hH.trans h, hcard, ∅, fun A ha B hb he =>
    disjoint_iff_inter_eq_empty.mp (hG A (hH ha) B (hH hb) he)⟩

theorem sunflower_one (h : F.Nonempty) : Sunflower F 1 := by
  obtain ⟨A, ha⟩ := h
  refine ⟨{A}, singleton_subset_iff.mpr ha, card_singleton A, ∅, ?_⟩
  simp

@[simp] theorem mem_star {A : Finset α} :
    A ∈ star F T ↔ A ∈ F ∧ T ⊆ A := mem_filter

theorem link_restore (h : G ⊆ link F T) :
    ∀ B ∈ G, B ∪ T ∈ F ∧ (B ∪ T) \ T = B := by
  intro B hb
  obtain ⟨A, ha, rfl⟩ := mem_image.mp (h hb)
  rw [sdiff_union_of_subset (mem_star.mp ha).2]
  exact ⟨(mem_star.mp ha).1, rfl⟩

theorem sunflower_of_link (h : Sunflower (link F T) r) : Sunflower F r := by
  obtain ⟨G, hG, hn, K, hk⟩ := h
  have hres := link_restore hG
  have hinj : Set.InjOn (fun B => B ∪ T) (G : Set (Finset α)) := by
    intro B hb C hc he
    exact (hres B hb).2.symm.trans ((congrArg (· \ T) he).trans (hres C hc).2)
  refine ⟨G.image (fun B => B ∪ T), ?_, (card_image_of_injOn hinj).trans hn, K ∪ T, ?_⟩
  · intro A ha
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
    exact (hres B hb).1
  · intro A ha B hb hab
    obtain ⟨C,hc,rfl⟩ := mem_image.mp ha
    obtain ⟨D,hd,rfl⟩ := mem_image.mp hb
    rw [← hk C hc D hd (fun he => hab (congrArg (· ∪ T) he))]
    exact (inter_union_distrib_right C D T).symm

theorem uniform_link (h : Uniform F w) (T : Finset α) : Uniform (link F T) (w - #T) := by
  intro B hb
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hb
  rw [card_sdiff_of_subset (mem_star.mp ha).2, h A (mem_star.mp ha).1]

theorem link_card (F : Finset (Finset α)) (T : Finset α) :
    #(link F T) = #(star F T) := by
  apply card_image_of_injOn
  intro B hb C hc he
  exact (sdiff_union_of_subset (mem_star.mp hb).2).symm.trans
    ((congrArg (· ∪ T) he).trans (sdiff_union_of_subset (mem_star.mp hc).2))

omit [DecidableEq α] in
theorem uniform_zero (h : Uniform F 0) : #F ≤ 1 := by
  apply card_le_one.mpr
  intro A ha B hb
  exact (card_eq_zero.mp (h A ha)).trans (card_eq_zero.mp (h B hb)).symm

theorem maximal_matching (F : Finset (Finset α)) :
    ∃ G ⊆ F, Matching G ∧ ∀ A ∈ F, A.Nonempty → ∃ B ∈ G, (A ∩ B).Nonempty := by
  classical
  let S := F.powerset.filter Matching
  have h0 : S.Nonempty := ⟨∅, by simp [S, Matching]⟩
  obtain ⟨G,hG,hmax⟩ := exists_max_image S card h0
  have hg := mem_filter.mp hG
  refine ⟨G,mem_powerset.mp hg.1,hg.2,?_⟩
  intro A ha hn
  by_contra! h
  have hgA : A ∉ G := fun he => hn.ne_empty (by simpa using h A he)
  have hdis : ∀ B ∈ G, Disjoint A B := by
    intro B hb
    exact disjoint_iff_inter_eq_empty.mpr (h B hb)
  have hi : insert A G ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ha (mem_powerset.mp hg.1)), ?_⟩
    intro B hb C hc hbc
    rcases mem_insert.mp hb with rfl|hb1 <;> rcases mem_insert.mp hc with rfl|hc1
    · exact (hbc rfl).elim
    · exact hdis C hc1
    · exact (hdis B hb1).symm
    · exact hg.2 B hb1 C hc1 hbc
  have hi' := hmax _ hi
  rw [card_insert_of_notMem hgA] at hi'
  exact Nat.not_succ_le_self _ hi'

theorem cover_bound (h : Uniform F (w+1)) (hG : G ⊆ F)
    (hh : ∀ A ∈ F, A.Nonempty → ∃ B ∈ G, (A ∩ B).Nonempty)
    (m : ℕ) (hm : ∀ x, #(star F {x}) ≤ m) : #F ≤ #G * (w+1) * m := by
  let U := G.biUnion id
  have hu : #U ≤ #G * (w+1) := calc
    #U ≤ ∑ B ∈ G, #B := card_biUnion_le
    _ = ∑ _B ∈ G, (w+1) := sum_congr rfl (fun B hb => h B (hG hb))
    _ = _ := by simp
  have hcover : F ⊆ U.biUnion (fun x => star F {x}) := by
    intro A ha
    obtain ⟨B,hb,x,hx⟩ := hh A ha (card_pos.mp (by rw [h A ha]; exact Nat.succ_pos _))
    exact mem_biUnion.mpr ⟨x,mem_biUnion.mpr ⟨B,hb,(mem_inter.mp hx).2⟩,
      mem_star.mpr ⟨ha,singleton_subset_iff.mpr (mem_inter.mp hx).1⟩⟩
  calc
    #F ≤ _ := card_le_card hcover
    _ ≤ ∑ x ∈ U, #(star F {x}) := card_biUnion_le
    _ ≤ ∑ _x ∈ U, m := sum_le_sum (fun x _ => hm x)
    _ = #U * m := by simp
    _ ≤ _ := Nat.mul_le_mul_right m hu

/-- The factorial threshold via an inclusion-maximal disjoint subfamily. -/
theorem erdos_rado (h : Uniform F w) (hn : w.factorial * (r-1)^w < #F) :
    Sunflower F r := by
  induction w generalizing F with
  | zero =>
    simp only [pow_zero, Nat.factorial_zero, mul_one] at hn
    exact (Nat.not_lt_of_le (uniform_zero h) hn).elim
  | succ w ih =>
    obtain ⟨G,hG,hdis,hh⟩ := maximal_matching F
    by_cases hr : r ≤ #G
    · exact of_matching hG hdis hr
    by_contra hf
    have hbound : ∀ x, #(star F {x}) ≤ w.factorial * (r-1)^w := by
      intro x
      by_contra! hx
      apply hf
      apply sunflower_of_link (T := {x})
      apply ih
      · simpa using uniform_link h {x}
      · rwa [link_card]
    have hle : #G ≤ r-1 := by omega
    apply Nat.not_le_of_lt hn
    calc
      #F ≤ #G * (w+1) * (w.factorial * (r-1)^w) := cover_bound h hG hh _ hbound
      _ ≤ (r-1) * (w+1) * (w.factorial * (r-1)^w) := by gcongr
      _ = _ := by rw [Nat.factorial_succ, pow_succ]; ring

end BooleanFourierAndSunflowers.Flower

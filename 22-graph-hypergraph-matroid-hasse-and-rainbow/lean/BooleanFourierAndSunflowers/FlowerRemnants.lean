module
public import BooleanFourierAndSunflowers.FlowerClassical

@[expose] public noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BooleanFourierAndSunflowers.Flower

open Finset
variable {α : Type*} [DecidableEq α]


open scoped Classical
variable {β : Type*} [DecidableEq β]

/-- On a uniform coloring, expose all the colors in S. -/
def draw [Fintype α] (S : Finset β) (χ : α → β) : Finset α :=
  univ.filter fun x => χ x ∈ S

omit [DecidableEq α] in
@[simp] theorem mem_draw [Fintype α] {S : Finset β} {χ : α → β} {x : α} :
    x ∈ draw S χ ↔ χ x ∈ S := by simp [draw]

/-- All completions of A using exposed points X still require at least d more points. -/
def Hard (F : Finset (Finset α)) (A X : Finset α) (d : ℕ) : Prop :=
  ∀ B ∈ F, B ⊆ A ∪ X → d ≤ #(B \ X)

def Miss (F : Finset (Finset α)) (X : Finset α) : Prop :=
  ∀ B ∈ F, ¬ B ⊆ X

/-- Decode a list of at most k candidate points using only the two exposed sets. -/
def candidates (F : Finset (Finset α)) (X Z : Finset α) (k : ℕ) : Finset α :=
  if h : ∃ B ∈ F, B ⊆ Z ∧ #(B \ X) < k then h.choose \ X else ∅

variable {F : Finset (Finset α)} {A X Y Z : Finset α} {d k : ℕ}

theorem candidates_card (F : Finset (Finset α)) (X Z : Finset α) (k : ℕ) :
    #(candidates F X Z k) ≤ k := by
  unfold candidates
  split
  next h => exact h.choose_spec.2.2.le
  next => simp

theorem hard_one_iff : Hard F A X 1 ↔ Miss F X := by
  constructor
  · intro h B hb hs
    have h1 := h B hb (hs.trans subset_union_right)
    rw [sdiff_eq_empty_iff_subset.mpr hs,card_empty] at h1
    exact Nat.not_succ_le_zero _ h1
  · intro h B hb _
    exact card_pos.mpr (nonempty_iff_ne_empty.mpr
      (fun he => h B hb (sdiff_eq_empty_iff_subset.mp he)))

theorem hard_miss (h : Hard F A Y d) (hd : 1 ≤ d) (hxy : X ⊆ Y) : Miss F X := by
  have hm : Miss F Y :=
    hard_one_iff.mp (show Hard F A Y 1 from fun B hb hs => hd.trans (h B hb hs))
  exact fun B hb hs => hm B hb (hs.trans hxy)

/-- Encoding step. Minimize the new remnant among completions with small old remnant.
Its points all belong to the visible part of any admissible decoded completion. -/
theorem remnant (hxy : X ⊆ Y) (hs : ¬ Hard F A X k) (hl : Hard F A Y d) :
    ∃ R ⊆ A, Disjoint R Y ∧ d ≤ #R ∧ R ⊆ candidates F X (Y ∪ R) k := by
  unfold Hard at hs
  push Not at hs
  obtain ⟨C,hc,hca,hck⟩ := hs
  let H := F.filter (fun B => B ⊆ A ∪ Y ∧ #(B \ X) < k)
  have hn : H.Nonempty :=
    ⟨C, mem_filter.mpr ⟨hc, hca.trans (union_subset_union (Subset.refl A) hxy), hck⟩⟩
  obtain ⟨B,hb,hmin⟩ := exists_min_image H (fun B => #(B \ Y)) hn
  obtain ⟨hbF,hba,hbk⟩ := mem_filter.mp hb
  let R := B \ Y
  have hra : R ⊆ A := by
    intro x hx
    exact (mem_union.mp (hba (mem_sdiff.mp hx).1)).resolve_right (mem_sdiff.mp hx).2
  have hry : Disjoint R Y := disjoint_left.mpr (fun _ hx => (mem_sdiff.mp hx).2)
  refine ⟨R,hra,hry,hl B hbF hba,?_⟩
  have hex : ∃ D ∈ F, D ⊆ Y ∪ R ∧ #(D \ X) < k := by
    refine ⟨B,hbF,?_,hbk⟩
    intro x hx
    by_cases hy : x ∈ Y
    · exact mem_union_left _ hy
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,hy⟩)
  rw [candidates, dite_eq_left hex]
  let D := hex.choose
  have hdz : D ⊆ Y ∪ R := hex.choose_spec.2.1
  have hda : D ⊆ A ∪ Y := hdz.trans
    (union_subset subset_union_right (hra.trans subset_union_left))
  have hdH : D ∈ H := mem_filter.mpr ⟨hex.choose_spec.1,hda,hex.choose_spec.2.2⟩
  have hdr : D \ Y ⊆ R := by
    intro x hx
    exact (mem_union.mp (hdz (mem_sdiff.mp hx).1)).resolve_left (mem_sdiff.mp hx).2
  change R ⊆ D \ X
  rw [← show D \ Y = R from eq_of_subset_of_card_le hdr (hmin D hdH)]
  exact sdiff_subset_sdiff (Subset.refl D) hxy

def recolor (R : Finset α) (b : β) (χ : α → β) : α → β :=
  fun x => if x ∈ R then b else χ x

variable [Fintype α] {R : Finset α} {S : Finset β} {χ : α → β} {b : β}

theorem draw_recolor_old (hb : b ∉ S) (hr : Disjoint R (draw (insert b S) χ)) :
    draw S (recolor R b χ) = draw S χ := by
  ext x
  by_cases h : x ∈ R
  · have hx : χ x ∉ S := fun he => disjoint_left.mp hr h (mem_draw.mpr (mem_insert_of_mem he))
    simp [recolor,h,hb,hx]
  · simp [recolor,h]

theorem draw_recolor_new (R : Finset α) (b : β) (χ : α → β) (S : Finset β) :
    draw (insert b S) (recolor R b χ) = draw (insert b S) χ ∪ R := by
  ext x
  by_cases h : x ∈ R <;> simp [recolor,h]

variable [Fintype β]

def misses (F : Finset (Finset α)) (S : Finset β) : Finset (α → β) :=
  univ.filter fun χ => Miss F (draw S χ)

def tail (F : Finset (Finset α)) (S : Finset β) (d : ℕ) :
    Finset ((α → β) × Finset α) :=
  (univ ×ˢ F).filter fun p => Hard F p.2 (draw S p.1) d

@[simp] theorem mem_misses : χ ∈ misses F S ↔ Miss F (draw S χ) := by simp [misses]

@[simp] theorem mem_tail : (χ,A) ∈ tail F S d ↔ A ∈ F ∧ Hard F A (draw S χ) d := by
  simp [tail]

theorem tail_one (F : Finset (Finset α)) (S : Finset β) :
    tail F S 1 = misses F S ×ˢ F := by
  ext ⟨χ,A⟩
  simp [hard_one_iff,and_comm]

/-- Record the original colors on R. All other colors are left untouched. -/
def undo (χ : α → β) (R : Finset α) : Finset (α → β) :=
  univ.image (fun g : (R → β) => fun x => if h : x ∈ R then g ⟨x,h⟩ else χ x)

theorem undo_card (χ : α → β) (R : Finset α) : #(undo χ R) ≤ Fintype.card β ^ #R := by
  apply card_image_le.trans
  simp

theorem undo_mem (χ : α → β) (R : Finset α) (b : β) : χ ∈ undo (recolor R b χ) R := by
  refine mem_image.mpr ⟨fun x => χ x, mem_univ _, ?_⟩
  funext x
  by_cases hx : x ∈ R <;> simp [hx,recolor]

def packets (F : Finset (Finset α)) (S : Finset β) (b : β) (d : ℕ) (χ : α → β) :=
  let L := candidates F (draw S χ) (draw (insert b S) χ) (4*d)
  (L.powerset.filter (fun R => d ≤ #R)).biUnion fun R => undo χ R ×ˢ star F R

theorem tail_cover (F : Finset (Finset α)) (hb : b ∉ S) (hd : 1 ≤ d) :
    tail F (insert b S) d ⊆ tail F S (4*d) ∪
      (misses F S).biUnion (packets F S b d) := by
  rintro ⟨χ,A⟩ h
  obtain ⟨ha,hnew⟩ := mem_tail.mp h
  by_cases hold : Hard F A (draw S χ) (4*d)
  · exact mem_union_left _ (mem_tail.mpr ⟨ha,hold⟩)
  have hxy : draw S χ ⊆ draw (insert b S) χ :=
    fun _ hx => mem_draw.mpr (mem_insert_of_mem (mem_draw.mp hx))
  obtain ⟨R,hra,hry,hrd,hrc⟩ := remnant hxy hold hnew
  have ho := draw_recolor_old hb hry
  apply mem_union_right
  refine mem_biUnion.mpr ⟨recolor R b χ,mem_misses.mpr (ho.symm ▸ hard_miss hnew hd hxy),?_⟩
  unfold packets
  refine mem_biUnion.mpr ⟨R,mem_filter.mpr ⟨mem_powerset.mpr ?_,hrd⟩,
    mem_product.mpr ⟨undo_mem _ _ _, mem_star.mpr ⟨ha,hra⟩⟩⟩
  rwa [ho,draw_recolor_new]

end BooleanFourierAndSunflowers.Flower

import ListEdgeColoringPfaffianAndBurnsideSystems.LecGame
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Range
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fintype.Card

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Galvin

/-! The vertices of the line graph are edge *identities*.  In particular, the two maps
may send different identities to the same pair of endpoints. -/

variable {E A B : Type} (L : E → A) (R : E → B)

def Line (x y : E) : Prop := x ≠ y ∧ (L x = L y ∨ R x = R y)

theorem line_symm {x y : E} (h : Line L R x y) : Line L R y x :=
  ⟨Ne.symm h.1, h.2.imp Eq.symm Eq.symm⟩

noncomputable def star (s : Finset E) (a : A) : Finset E := by
  classical
  exact s.filter (fun e => L e = a)

variable {L R} {s t : Finset E} {k : ℕ} {e x y : E}

@[simp] theorem mem_star {a : A} : x ∈ star L s a ↔ x ∈ s ∧ L x = a := by
  classical
  exact Finset.mem_filter

theorem star_mono (L : E → A) (a : A) (h : s ⊆ t) : star L s a ⊆ star L t a := by
  intro x hx
  exact mem_star.mpr ⟨h (mem_star.mp hx).1, (mem_star.mp hx).2⟩

theorem star_strict (L : E → A) (h : s ⊆ t) (he : e ∈ t) (he' : e ∉ s) :
    (star L s (L e)).card < (star L t (L e)).card := by
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset (star_mono L _ h)).mpr
  exact ⟨e, mem_star.mpr ⟨he, rfl⟩, fun hx => he' (mem_star.mp hx).1⟩

def Bounded (L : E → A) (s : Finset E) (k : ℕ) : Prop :=
  ∀ a, (star L s a).card ≤ k

theorem Bounded.mono (hb : Bounded L t k) (h : s ⊆ t) : Bounded L s k :=
  fun a => (Finset.card_le_card (star_mono L a h)).trans (hb a)

theorem Bounded.missing (hb : Bounded L t k) (h : s ⊆ t) (he : e ∈ t)
    (he' : e ∉ s) (c : E → ℕ) : ∃ i < k, ∀ x ∈ s, L x = L e → c x ≠ i := by
  have lt : ((star L s (L e)).image c).card < (Finset.range k).card := by
    rw [Finset.card_range]
    exact lt_of_le_of_lt Finset.card_image_le ((star_strict L h he he').trans_le (hb _))
  obtain ⟨i, hi, hni⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  exact ⟨i, Finset.mem_range.mp hi, fun x hx hl hc =>
    hni (Finset.mem_image.mpr ⟨x, mem_star.mpr ⟨hx, hl⟩, hc⟩)⟩

/-- No finiteness assumption on either class of vertices is needed. -/
noncomputable def maxStar (L : E → A) (s : Finset E) : ℕ :=
  s.sup (fun e => (star L s (L e)).card)

theorem maxStar_le_iff : maxStar L s ≤ k ↔ Bounded L s k := by
  constructor
  · intro h a
    by_cases hne : (star L s a).Nonempty
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨hx', rfl⟩ := mem_star.mp hx
      exact (Finset.le_sup (f := fun e => (star L s (L e)).card) hx').trans h
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _
  exact fun h => Finset.sup_le fun e _ => h (L e)

noncomputable def degree (L : E → A) (R : E → B) (s : Finset E) : ℕ :=
  max (maxStar L s) (maxStar R s)

theorem degree_le_iff : degree L R s ≤ k ↔ Bounded L s k ∧ Bounded R s k := by
  rw [degree, max_le_iff, maxStar_le_iff, maxStar_le_iff]

def ProperOn (L : E → A) (R : E → B) (s : Finset E) (c : E → ℕ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, Line L R x y → c x ≠ c y

variable {c : E → ℕ}

theorem ProperOn.mono (hp : ProperOn L R t c) (h : s ⊆ t) : ProperOn L R s c :=
  fun x hx y hy => hp x (h hx) y (h hy)

theorem ProperOn.eq_of_color (hp : ProperOn L R s c) (hx : x ∈ s) (hy : y ∈ s)
    (hxy : L x = L y ∨ R x = R y) (hc : c x = c y) : x = y := by
  by_contra hn
  exact hp x hx y hy ⟨hn, hxy⟩ hc

theorem bounded_of_injective (hc : ∀ x ∈ s, c x < k)
    (hinj : ∀ x ∈ s, ∀ y ∈ s, L x = L y → c x = c y → x = y) : Bounded L s k := by
  intro a
  calc
    _ ≤ (Finset.range k).card := by
      apply Finset.card_le_card_of_injOn c
      · exact fun x hx => Finset.mem_range.mpr (hc x (mem_star.mp hx).1)
      intro x hx y hy he
      obtain ⟨hx', hxL⟩ := mem_star.mp hx
      obtain ⟨hy', hyL⟩ := mem_star.mp hy
      exact hinj x hx' y hy' (hxL.trans hyL.symm) he
    _ = _ := Finset.card_range _

theorem ProperOn.degree_le (hp : ProperOn L R s c) (hc : ∀ x ∈ s, c x < k) :
    degree L R s ≤ k := by
  rw [degree_le_iff]
  exact ⟨bounded_of_injective hc fun _ hx _ hy hl => hp.eq_of_color hx hy (.inl hl),
    bounded_of_injective hc fun _ hx _ hy hr => hp.eq_of_color hx hy (.inr hr)⟩


end Lec.Galvin

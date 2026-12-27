module

public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace StructuralGraphsAndMatroidFlow
open Finset
open scoped Classical

open Relation

variable {V : Type*} {G : SimpleGraph V} {d a b : ℕ} {x y z : V} {c : V → V → ℕ}

/-- Symmetric edge labeling; values on nonedges are immaterial. -/
def EdgeColors (G : SimpleGraph V) (d : ℕ) (c : V → V → ℕ) : Prop :=
  (∀ u v, G.Adj u v → c u v = c v u) ∧
  (∀ u v, G.Adj u v → c u v < d) ∧
  ∀ u v w, G.Adj u v → G.Adj u w → c u v = c u w → v = w

def Absent (G : SimpleGraph V) (c : V → V → ℕ) (x : V) (a : ℕ) : Prop :=
  ∀ y, G.Adj x y → c x y ≠ a

lemma exists_absent [Fintype V] [DecidableRel G.Adj] (c : V → V → ℕ)
    (h : G.degree x < d) : ∃ a < d, Absent G c x a := by
  obtain ⟨a, ha, ha'⟩ := exists_mem_notMem_of_card_lt_card
    (show ((G.neighborFinset x).image (c x)).card < (range d).card by
      rw [card_range]; exact card_image_le.trans_lt h)
  exact ⟨a, mem_range.mp ha, fun y hy h' => ha' (mem_image.mpr
    ⟨y, (G.mem_neighborFinset x y).mpr hy, h'⟩)⟩

/-- A state specifies the vertex and which of the two colors is due next. -/
def KempeStep (G : SimpleGraph V) (c : V → V → ℕ) (a b : ℕ) (u v : V × Bool) :
    Prop :=
  G.Adj u.1 v.1 ∧ c u.1 v.1 = (if u.2 then a else b) ∧ v.2 = !u.2

def Kempe (G : SimpleGraph V) (c : V → V → ℕ) (x : V) (a b : ℕ) (v : V) : Prop :=
  ∃ i, ReflTransGen (KempeStep G c a b) (x, false) (v, i)

lemma kempe_step_unique (h : EdgeColors G d c) (a b : ℕ) :
    Relator.RightUnique (KempeStep G c a b) := by
  intro u v w hv hw
  exact Prod.ext (h.2.2 _ _ _ hv.1 hw.1 (hv.2.1.trans hw.2.1.symm)) (hv.2.2.trans hw.2.2.symm)

lemma kempe_closed (h : EdgeColors G d c) (ha : Absent G c x a) (hyz : G.Adj y z)
    (hyzc : c y z = a ∨ c y z = b) (hy : Kempe G c x a b y) : Kempe G c x a b z := by
  obtain ⟨i, hi⟩ := hy
  by_cases hc : c y z = (if i then a else b)
  · exact ⟨!i, hi.tail ⟨hyz, hc, rfl⟩⟩
  rcases hi.cases_tail with he | ⟨⟨w, j⟩, hw, hwy⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact (hc (hyzc.resolve_left (ha z hyz))).elim
  obtain ⟨hwy, hwc, hj⟩ := hwy
  change i = !j at hj
  subst i
  have he : c y w = c y z := by
    rw [h.1 _ _ hwy.symm, hwc]
    cases j <;> simp_all only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte] <;> tauto
  have hwz := h.2.2 _ _ _ hwy.symm hyz he
  exact ⟨j, hwz ▸ hw⟩

lemma kempe_terminal (h : EdgeColors G d c)
    (hy : Kempe G c x a b y) (hby : Absent G c y b) :
    ReflTransGen (KempeStep G c a b) (x, false) (y, false) := by
  obtain ⟨i, hi⟩ := hy
  cases i
  · exact hi
  rcases hi.cases_tail with he | ⟨⟨w, j⟩, _, hwy, hwc, hj⟩
  · cases he
  change true = !j at hj
  have he : j = false := by cases j <;> simp at hj ⊢
  subst j
  exact (hby w hwy.symm ((h.1 _ _ hwy.symm).trans hwc)).elim

lemma kempe_end_unique (h : EdgeColors G d c)
    (hy : Kempe G c x a b y) (hby : Absent G c y b)
    (hz : Kempe G c x a b z) (hbz : Absent G c z b) : y = z := by
  have aux : ∀ u v : V, Absent G c u b →
      ReflTransGen (KempeStep G c a b) (u, false) (v, false) → u = v := by
    intro u v hu hv
    rcases hv.cases_head with he | ⟨w, huv, _⟩
    · exact (Prod.mk.inj he).1
    exact (hu w.1 huv.1 huv.2.1).elim
  rcases ReflTransGen.total_of_right_unique (kempe_step_unique h a b)
    (kempe_terminal h hy hby) (kempe_terminal h hz hbz) with h' | h'
  · exact aux y z hby h'
  exact (aux z y hbz h').symm

/-- Switch on every component except the center component. -/
noncomputable def kempeSwitch (G : SimpleGraph V) (c : V → V → ℕ) (x : V)
    (a b : ℕ) (u v : V) : ℕ :=
  if Kempe G c x a b u then c u v else Equiv.swap a b (c u v)

lemma kempeSwitch_center (G : SimpleGraph V) (c : V → V → ℕ) (x : V) (a b : ℕ) :
    kempeSwitch G c x a b x = c x := by
  funext v
  exact ite_eq_left (show Kempe G c x a b x from ⟨false, .refl⟩)

lemma kempeSwitch_valid (h : EdgeColors G d c) (ha : Absent G c x a)
    (ha' : a < d) (hb : b < d) :
    EdgeColors G d (kempeSwitch G c x a b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v huv
    by_cases h' : c u v = a ∨ c u v = b
    · have h'' : Kempe G c x a b u ↔ Kempe G c x a b v :=
        ⟨kempe_closed h ha huv h', kempe_closed h ha huv.symm (by rwa [← h.1 _ _ huv])⟩
      simp only [kempeSwitch, h'', h.1 _ _ huv]
    push Not at h'
    simp [kempeSwitch, ← h.1 _ _ huv, Equiv.swap_apply_of_ne_of_ne h'.1 h'.2]
  · intro u v huv
    simp only [kempeSwitch, Equiv.swap_apply_def]
    split_ifs <;> first | exact ha' | exact hb | exact h.2.1 _ _ huv
  intro u v w huv huw he
  apply h.2.2 _ _ _ huv huw
  unfold kempeSwitch at he
  split at he
  · exact he
  exact (Equiv.swap a b).injective he

end StructuralGraphsAndMatroidFlow

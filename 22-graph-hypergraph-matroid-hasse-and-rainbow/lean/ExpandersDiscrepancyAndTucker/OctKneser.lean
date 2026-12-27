module
public import Mathlib.Order.Interval.Finset.Fin
public import ExpandersDiscrepancyAndTucker.OctDolnikov

/-! Chromatic number, including the empty graph and perfect matching cases. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExpandersDiscrepancyAndTucker.Oct
open Finset

variable {α β : Type} [DecidableEq α] [DecidableEq β]

abbrev KVertex (n k : ℕ) := {A : Finset (Fin n) // A.card = k}

def KG (n k : ℕ) : SimpleGraph (KVertex n k) :=
  disjointness (fun A : Finset (Fin n) => A.card = k)

variable {n k : ℕ}

theorem kneser_lower (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    ↑(n - 2 * k + 2) ≤ (KG n k).chromaticNumber := by
  let H := fun A : Finset (Fin n) => A.card = k
  have bound : ∀ A, Avoids H A → A.card < k := by
    intro A ha
    by_contra! h
    obtain ⟨E, hE, he⟩ := exists_subset_card_eq h
    exact ha E he hE
  have hd : ∀ A B, Disjoint A B → Avoids H A → Avoids H B → A.card + B.card ≤ 2*k - 2 := by
    intro A B _ ha hb
    have := bound A ha
    have := bound B hb
    omega
  have he : ∀ E, H E → E.Nonempty := fun E h => card_pos.mp (by rw [show E.card = k from h]; omega)
  rw [show n - 2*k + 2 = Fintype.card (Fin n) - (2*k - 2) by rw [Fintype.card_fin]; omega]
  exact dolnikov he hd

/-- A distinct color for each of the first n−2k+1 elements and one for the tail. -/
def leastColor (D : Finset (Fin n)) (A : KVertex n k) : Option D :=
  if h : (A.val ∩ D).Nonempty then
    some ⟨(A.val ∩ D).min' h, (mem_inter.mp (min'_mem _ h)).2⟩
  else none

theorem leastColor_valid (D : Finset (Fin n)) (hD : D.card = n - 2*k + 1)
    {A B : KVertex n k} (hadj : (KG n k).Adj A B) : leastColor D A ≠ leastColor D B := by
  intro he
  have hd : Disjoint A.val B.val := hadj.2
  unfold leastColor at he
  split at he <;> split at he
  · rename_i ha hb
    have hmin : (A.val ∩ D).min' ha = (B.val ∩ D).min' hb :=
      congrArg Subtype.val (Option.some.inj he)
    have hm := (mem_inter.mp (min'_mem _ ha)).1
    rw [hmin] at hm
    exact disjoint_left.mp hd hm (mem_inter.mp (min'_mem _ hb)).1
  · contradiction
  · contradiction
  · rename_i ha hb
    have hu : Disjoint (A.val ∪ B.val) D :=
      disjoint_union_left.mpr
        ⟨disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp ha),
         disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hb)⟩
    have h := card_le_univ ((A.val ∪ B.val) ∪ D)
    rw [card_union_of_disjoint hu, card_union_of_disjoint hd, A.property, B.property,
      Fintype.card_fin] at h
    omega

theorem kneser_upper (hk : 1 ≤ k) (hn : 2*k ≤ n) : (KG n k).Colorable (n - 2*k + 2) := by
  let D : Finset (Fin n) := Iio (⟨n - 2*k + 1, by omega⟩ : Fin n)
  have hD : D.card = n - 2*k + 1 := by simp [D]
  let c : (KG n k).Coloring (Option D) :=
    SimpleGraph.Coloring.mk (leastColor D) (leastColor_valid D hD)
  simpa [hD, Nat.add_assoc] using c.colorable

/-- Lovász–Kneser via the signed-face labeling argument. -/
theorem lovasz_kneser (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    (KG n k).chromaticNumber = ↑(n - 2*k + 2) :=
  le_antisymm (kneser_upper hk hn).chromaticNumber_le (kneser_lower hk hn)

theorem kneser_empty (h : n < k) : (KG n k).chromaticNumber = 0 := by
  rw [SimpleGraph.chromaticNumber_eq_zero_iff]
  refine ⟨fun A => ?_⟩
  have hA := card_le_univ A.val
  rw [A.property, Fintype.card_fin] at hA
  omega

theorem kneser_edgeless (h : n < 2*k) : KG n k = ⊥ := by
  apply SimpleGraph.ext
  funext A B
  rw [eq_iff_iff, SimpleGraph.bot_adj]
  refine iff_false_intro fun hadj => ?_
  have hAB := card_le_univ (A.val ∪ B.val)
  rw [card_union_of_disjoint hadj.2, A.property, B.property, Fintype.card_fin] at hAB
  omega

theorem kneser_one (hk : k ≤ n) (h : n < 2*k) : (KG n k).chromaticNumber = 1 := by
  obtain ⟨A, _, hA⟩ := exists_subset_card_eq
    (show k ≤ (univ : Finset (Fin n)).card by simpa)
  exact SimpleGraph.chromaticNumber_eq_one_iff.mpr ⟨kneser_edgeless h, ⟨⟨A, hA⟩⟩⟩

theorem kneser_matching (hk : 1 ≤ k) (A : KVertex (2*k) k) :
    ∃! B, (KG (2*k) k).Adj A B := by
  let B : KVertex (2*k) k :=
    ⟨A.valᶜ, by rw [card_compl, Fintype.card_fin, A.property]; omega⟩
  have hd : Disjoint A.val B.val := disjoint_compl_right
  have hne : A ≠ B := by
    intro he
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < A.val.card by rw [A.property]; omega)
    exact disjoint_left.mp hd hx (he ▸ hx)
  refine ⟨B, ⟨hne, hd⟩, fun C hc => Subtype.ext ?_⟩
  exact eq_of_subset_of_card_le (subset_compl_iff_disjoint_right.mpr hc.2.symm)
    (by rw [B.property, C.property])

theorem kneser_two (hk : 1 ≤ k) : (KG (2*k) k).chromaticNumber = 2 := by
  simpa using lovasz_kneser hk (le_refl (2*k))

theorem petersen_three : (KG 5 2).chromaticNumber = 3 := by
  exact lovasz_kneser (k := 2) (n := 5) (by decide) (by decide)

end ExpandersDiscrepancyAndTucker.Oct

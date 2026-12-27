module
public import BooleanFourierAndSunflowers.FlowerLogarithms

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
variable {F : Finset (Finset α)} {A X : Finset α} {w s κ : ℕ}

/-- The size of Rao's smallest leftover. Only the branch A ∈ F enters the average. -/
def leftover (F : Finset (Finset α)) (A X : Finset α) : ℕ :=
  let H := F.filter (fun B => B ⊆ A ∪ X)
  if h : H.Nonempty then H.inf' h (fun B => #(B \ X)) else 0

theorem leftover_spec (ha : A ∈ F) (X : Finset α) :
    (∃ B ∈ F, B ⊆ A ∪ X ∧ #(B \ X) = leftover F A X) ∧
      ∀ B ∈ F, B ⊆ A ∪ X → leftover F A X ≤ #(B \ X) := by
  let H := F.filter (fun B => B ⊆ A ∪ X)
  have hn : H.Nonempty := ⟨A, mem_filter.mpr ⟨ha,subset_union_left⟩⟩
  have he : leftover F A X = H.inf' hn (fun B => #(B \ X)) := by
    unfold leftover
    exact dite_eq_left hn
  rw [he]
  constructor
  · obtain ⟨B,hb,hmin⟩ := exists_mem_eq_inf' hn (fun B => #(B \ X))
    exact ⟨B,(mem_filter.mp hb).1,(mem_filter.mp hb).2,hmin.symm⟩
  · intro B hb hsub
    exact inf'_le _ (mem_filter.mpr ⟨hb,hsub⟩)

theorem leftover_le (hu : Uniform F w) (ha : A ∈ F) (X : Finset α) :
    leftover F A X ≤ w :=
  ((leftover_spec ha X).2 A ha subset_union_left).trans
    ((card_le_card sdiff_subset).trans (hu A ha).le)

theorem hard_iff_le_leftover (ha : A ∈ F) {d : ℕ} :
    Hard F A X d ↔ d ≤ leftover F A X := by
  obtain ⟨⟨B,hb,hsub,he⟩,hmin⟩ := leftover_spec ha X
  exact ⟨fun h => (h B hb hsub).trans he.le, fun h C hc hC => h.trans (hmin C hc hC)⟩

theorem leftover_layers (hu : Uniform F w) (ha : A ∈ F) (X : Finset α) (hs : 1 ≤ s) :
    (∑ d ∈ range w, if Hard F A X (s*(d+1)) then 1 else 0) = leftover F A X / s := by
  rw [← card_filter]
  have he : (range w).filter (fun d => Hard F A X (s*(d+1))) =
      range (leftover F A X / s) := by
    ext d
    simp only [mem_filter,mem_range,hard_iff_le_leftover ha]
    rw [mul_comm s, ← Nat.le_div_iff_mul_le hs]
    have hle := (Nat.div_le_self (leftover F A X) s).trans (leftover_le hu ha X)
    omega
  rw [he,card_range]

variable [Fintype α] [Fintype β]

def layers (F : Finset (Finset α)) (S : Finset β) (w s : ℕ) :=
  ∑ d ∈ range w, #(tail F S (s*(d+1)))

theorem layers_eq (hu : Uniform F w) (S : Finset β) (hs : 1 ≤ s) :
    layers F S w s = ∑ χ : α → β, ∑ A ∈ F, leftover F A (draw S χ) / s := by
  simp only [layers,tail,card_filter]
  rw [sum_comm,sum_product]
  refine sum_congr rfl fun χ _ => sum_congr rfl fun A ha => ?_
  exact leftover_layers hu ha (draw S χ) hs

theorem layers_floor (hu : Uniform F w) (S : Finset β) :
    4 * layers F S w 4 ≤ layers F S w 1 := by
  rw [layers_eq hu S (by decide : 1 ≤ 4),layers_eq hu S le_rfl,mul_sum]
  apply sum_le_sum
  intro χ _
  rw [mul_sum]
  apply sum_le_sum
  intro A _
  rw [Nat.div_one,mul_comm]
  exact Nat.div_mul_le_self _ _

theorem layers_err (h : Spread F κ) (hk : 64 * Fintype.card β ≤ κ)
    {S : Finset β} {b : β} (hb : b ∉ S) (w : ℕ) :
    4^w * (3 * layers F (insert b S) w 1) + #(tail F S 1) ≤
      4^w * (3 * layers F S w 4 + #(tail F S 1)) := by
  induction w with
  | zero => simp [layers]
  | succ n ih =>
    have hh := one_step h hk hb (Nat.succ_pos n)
    have h1 := Nat.mul_le_mul_left 4 ih
    have h2 := Nat.mul_le_mul_left 3 hh
    simp only [layers, sum_range_succ,one_mul,pow_succ] at h1 h2 ⊢
    linarith only [h1,h2]

/-- Contraction of the expected number of uncovered points in one fresh color. -/
theorem expected_step (hu : Uniform F w) (hw : 1 ≤ w) (h : Spread F κ)
    (hk : 64 * Fintype.card β ≤ κ) {S : Finset β} {b : β} (hb : b ∉ S) :
    12 * layers F (insert b S) w 1 ≤ 7 * layers F S w 1 := by
  have h1 := layers_err h hk hb w
  have h2 := Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans h1)
    (Nat.one_le_pow w 4 (by decide))
  have h3 : #(tail F S 1) ≤ layers F S w 1 :=
    single_le_sum (s := range w) (f := fun d => #(tail F S (1*(d+1))))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (show 0 < w from hw))
  have h4 := layers_floor hu S
  omega

/-- Bernoulli version of the expected-leftover estimate.
Each point independently belongs to the revealed set with probability |S|/|β|. -/
theorem expected_leftover (hu : Uniform F w) (hw : 1 ≤ w) (h : Spread F κ)
    (hk : 64 * Fintype.card β ≤ κ) (S : Finset β) :
    12^#S * (∑ χ : α → β, ∑ A ∈ F, leftover F A (draw S χ)) ≤
      7^#S * w * (Fintype.card (α → β) * #F) := by
  have he (T : Finset β) : layers F T w 1 =
      ∑ χ : α → β, ∑ A ∈ F, leftover F A (draw T χ) := by
    rw [layers_eq hu T le_rfl]
    simp only [Nat.div_one]
  rw [← he]
  induction S using Finset.induction_on with
  | empty =>
    rw [card_empty, pow_zero,pow_zero,one_mul,one_mul,he]
    calc
      _ ≤ ∑ _χ : α → β, ∑ _A ∈ F, w := sum_le_sum fun _ _ => sum_le_sum fun _ ha =>
        leftover_le hu ha _
      _ = _ := by simp only [sum_const, nsmul_eq_mul,card_univ,Nat.cast_id]; ring
  | @insert b S hb ih =>
    rw [card_insert_of_notMem hb,pow_succ,pow_succ]
    calc
      _ = 12^#S * (12 * layers F (insert b S) w 1) := by ring
      _ ≤ 12^#S * (7 * layers F S w 1) :=
        Nat.mul_le_mul_left _ (expected_step hu hw h hk hb)
      _ = 7 * (12^#S * layers F S w 1) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ ih).trans (le_of_eq (by ring))

end BooleanFourierAndSunflowers.Flower

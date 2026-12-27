module
public import BooleanFourierAndSunflowers.FlowerHitting

@[expose] public noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BooleanFourierAndSunflowers.Flower

open Finset
variable {α : Type*} [DecidableEq α]


open scoped Classical
variable [Fintype α]
variable {F : Finset (Finset α)} {κ w t c r : ℕ}

def emptyRows (F : Finset (Finset α)) (χ : α → Fin c × Fin t) :=
  univ.filter (fun i => Miss F (draw (row i t) χ))

theorem count_rows (F : Finset (Finset α)) (c t : ℕ) :
    ∑ χ : α → Fin c × Fin t, #(emptyRows F χ) =
      ∑ i : Fin c, #(misses F (row i t)) := by
  simp only [emptyRows,misses,card_filter]
  rw [sum_comm]

theorem good_coloring (hu : Uniform F w) (hn : F.Nonempty) (h : Spread F κ)
    (hr : 1 ≤ r) (ht : 1 ≤ t) (hs : 2*w ≤ 2^t) (hk : 64 * (2*r*t) ≤ κ) :
    ∃ χ : α → Fin (2*r) × Fin t, #(emptyRows F χ) ≤ r := by
  let Ω := α → Fin (2*r) × Fin t
  have hk' : 64 * Fintype.card (Fin (2*r) × Fin t) ≤ κ := by simpa using hk
  have hupper : ∑ χ : Ω, #(emptyRows F χ) ≤ Fintype.card Ω * r := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
    rw [count_rows, mul_sum]
    calc
      _ ≤ ∑ _i : Fin (2*r), Fintype.card Ω := by
        apply sum_le_sum
        intro i _
        have hp := hitting hu hn h hk' (row i t)
        rw [row_card] at hp
        have h1 := (Nat.mul_le_mul_right _ hs).trans hp
        rw [mul_comm 2 w,mul_assoc] at h1
        by_cases hw : w = 0
        · rw [hw,zero_mul] at hp
          have hz := Nat.eq_zero_of_le_zero hp
          rw [(mul_eq_zero.mp hz).resolve_left (by exact pow_ne_zero _ (by decide)),mul_zero]
          exact Nat.zero_le _
        · exact Nat.le_of_mul_le_mul_left h1 (Nat.pos_of_ne_zero hw)
      _ = _ := by
        rw [sum_const_nat (m := Fintype.card Ω) (fun _ _ => rfl),card_fin]
        ring
  have hi : Nonempty Ω := ⟨fun _ => (⟨0, by omega⟩,⟨0,ht⟩)⟩
  by_contra! hfail
  have hlo : (∑ _χ : Ω, r) < ∑ χ : Ω, #(emptyRows F χ) :=
    sum_lt_sum_of_nonempty univ_nonempty fun χ _ => hfail χ
  rw [sum_const_nat (m := r) (fun _ _ => rfl),card_univ] at hlo
  exact (Nat.not_lt_of_le hupper) hlo

theorem matching_of_rows (hu : Uniform F w) (hw : 1 ≤ w)
    (χ : α → Fin c × Fin t) (hs : r ≤ c - #(emptyRows F χ)) :
    ∃ G ⊆ F, Matching G ∧ #G = r := by
  have hr : r ≤ #((emptyRows F χ)ᶜ) := by rwa [card_compl,Fintype.card_fin]
  obtain ⟨T,hT,hcard⟩ := exists_subset_card_eq hr
  have hA : ∀ i : T, ∃ A ∈ F, A ⊆ draw (row i.val t) χ := by
    intro i
    by_contra h
    apply mem_compl.mp (hT i.property)
    exact mem_filter.mpr ⟨mem_univ _,fun A ha hsub => h ⟨A,ha,hsub⟩⟩
  choose A ha had using hA
  have hsep : ∀ i j : T, i ≠ j → Disjoint (A i) (A j) := by
    intro i j hij
    apply disjoint_left.mpr
    intro x hxi hxj
    have hi := mem_row.mp (mem_draw.mp (had i hxi))
    have hj := mem_row.mp (mem_draw.mp (had j hxj))
    exact hij (Subtype.ext (hi.symm.trans hj))
  have hinj : Function.Injective A := by
    intro i j he
    by_contra hij
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #(A i) by rw [hu _ (ha i)]; exact hw)
    exact disjoint_left.mp (hsep i j hij) hx (he ▸ hx)
  refine ⟨univ.image A,?_,?_,?_⟩
  · intro B hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    exact ha i
  · intro B hb C hc hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    obtain ⟨j,_,rfl⟩ := mem_image.mp hc
    exact hsep i j (fun he => hne (congrArg A he))
  · rw [card_image_of_injective _ hinj, card_univ,Fintype.card_coe,hcard]

/-- The number of colors needed by the encoding argument. -/
def threshold (w r : ℕ) := 128*r*(Nat.log 2 w + 2)

/-- A disjoint packing at the logarithmic spread threshold. -/
theorem spread_matching (hu : Uniform F w) (hn : F.Nonempty) (h : Spread F κ)
    (hw : 1 ≤ w) (hr : 1 ≤ r) (hk : threshold w r ≤ κ) :
    ∃ G ⊆ F, Matching G ∧ #G = r := by
  let t := Nat.log 2 w + 2
  have hs : 2*w ≤ 2^t := by
    dsimp [t]
    rw [pow_succ 2 (Nat.log 2 w + 1), mul_comm 2]
    exact Nat.mul_le_mul_right 2 (Nat.lt_pow_succ_log_self (by decide) w).le
  have hk' : 64 * (2*r*t) ≤ κ := by
    apply le_trans _ hk
    dsimp [threshold,t]
    exact le_of_eq (by ring)
  obtain ⟨χ,hχ⟩ := good_coloring hu hn h hr (by dsimp [t]; omega) hs hk'
  exact matching_of_rows hu hw χ (by omega)


theorem threshold_mono {u : ℕ} (hu : u ≤ w) (r : ℕ) :
    threshold u r ≤ threshold w r :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right hu) _)

omit [Fintype α] in
theorem dense_link (hu : Uniform F w) (hn : κ^w < #F) (hs : ¬ Spread F κ) :
    ∃ T : Finset α, w - #T < w ∧ κ^(w - #T) < #(link F T) := by
  unfold Spread at hs
  push Not at hs
  obtain ⟨T,hT⟩ := hs
  have hpos : 0 < #T := by
    by_contra! he
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero he),card_empty,pow_zero,one_mul] at hT
    exact (Nat.not_lt_of_le (card_filter_le _ _)) hT
  have hne : (star F T).Nonempty := by
    apply card_pos.mp
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,mul_zero] at hT
    exact Nat.not_lt_zero _ hT
  obtain ⟨A,ha⟩ := hne
  have hle : #T ≤ w := (card_le_card (mem_star.mp ha).2).trans (hu A (mem_star.mp ha).1).le
  refine ⟨T,Nat.sub_lt (hpos.trans_le hle) hpos,?_⟩
  rw [link_card]
  apply Nat.lt_of_mul_lt_mul_left (a := κ^#T)
  rw [← pow_add,Nat.add_sub_of_le hle]
  exact hn.trans hT

/-- Improvement with a fixed integer parameter throughout the link induction. -/
theorem sunflower_of_threshold (hu : Uniform F w) (hr : 1 ≤ r)
    (hk : threshold w r ≤ κ) (hn : κ^w < #F) : Sunflower F r := by
  induction w using Nat.strong_induction_on generalizing F with
  | ind w ih =>
    have hw : 1 ≤ w := by
      by_contra! he
      have hz : w = 0 := by omega
      subst w
      rw [pow_zero] at hn
      exact (Nat.not_lt_of_le (uniform_zero hu)) hn
    by_cases h : Spread F κ
    · obtain ⟨G,hG,hm,hc⟩ := spread_matching hu (card_pos.mp (Nat.zero_lt_of_lt hn)) h hw hr hk
      exact of_matching hG hm hc.ge
    obtain ⟨T,ht,hL⟩ := dense_link hu hn h
    exact sunflower_of_link (ih _ ht (uniform_link hu T) ((threshold_mono ht.le r).trans hk) hL)

/-- Explicit Bell–Chueluecha–Warnke order of magnitude, with base-two integer logarithm. -/
theorem improved_sunflower (hu : Uniform F w) (hr : 1 ≤ r)
    (hn : (128*r*(Nat.log 2 w + 2))^w < #F) : Sunflower F r :=
  sunflower_of_threshold hu hr le_rfl hn

end BooleanFourierAndSunflowers.Flower

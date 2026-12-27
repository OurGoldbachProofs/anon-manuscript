/-
The finite encoding adapts Jing Qian's proof (2026), MIT license in LICENSE.
-/
import FranklUnionClosedEntropy.FucBoppana
import FranklUnionClosedEntropy.FucStructural

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true
set_option maxHeartbeats 750000

namespace FranklUnionClosedEntropy

variable {α : Type*} [DecidableEq α]

def unionCount (F : Finset (Finset α)) (U : Finset α) : ℕ :=
  ∑ A ∈ F, multiplicity F A U

noncomputable def receiptEntropy (F : Finset (Finset α)) : ℝ :=
  ∑ U ∈ F, Real.negMulLog (unionCount F U / (F.card : ℝ)^2)

theorem receipt_bound (F : Finset (Finset α)) (hn : F.Nonempty)
    (hclosed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    {p : ℝ} (hno : ∀ x : α, ((F.filter fun A => x ∈ A).card : ℝ) ≤ p * F.card) :
    (1 - p) * Real.log F.card ≤ golden * receiptEntropy F := by
    have hcard := Finset.card_pos.mpr hn
    let U : Finset α := F.biUnion id
    let n : ℕ := Fintype.card {x // x ∈ U}
    let e : Fin n ≃ {x // x ∈ U} := (Fintype.equivFin {x // x ∈ U}).symm
    let enc : Finset α → Word n := fun A i => decide ((e i).val ∈ A)
    have henc_inj : Set.InjOn enc (F : Set (Finset α)) := by
      intro A hA B hB hab
      ext x
      constructor
      · intro hxA
        have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨A, hA, hxA⟩
        let i : Fin n := e.symm ⟨x, hxU⟩
        have hEq : enc A i = enc B i := congrFun hab i
        simp only [enc, i, Equiv.apply_symm_apply, decide_eq_decide] at hEq
        exact hEq.mp hxA
      · intro hxB
        have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨B, hB, hxB⟩
        let i : Fin n := e.symm ⟨x, hxU⟩
        have hEq : enc A i = enc B i := congrFun hab i
        simp only [enc, i, Equiv.apply_symm_apply, decide_eq_decide] at hEq
        exact hEq.mpr hxB
    have henc_union : ∀ A B : Finset α, bitOr (enc A) (enc B) = enc (A ∪ B) := by
      intro A B
      funext i
      simp [bitOr, enc, Finset.mem_union]
    let S : Finset (Word n) := F.image enc
    have hS_card : S.card = F.card := Finset.card_image_of_injOn henc_inj
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (by omega)
    have hS_closed : ∀ w₁ ∈ S, ∀ w₂ ∈ S, bitOr w₁ w₂ ∈ S := by
      intro w₁ hw₁ w₂ hw₂
      rcases Finset.mem_image.mp hw₁ with ⟨A, hA, rfl⟩
      rcases Finset.mem_image.mp hw₂ with ⟨B, hB, rfl⟩
      rw [henc_union]
      exact Finset.mem_image.mpr ⟨A ∪ B, hclosed A hA B hB, rfl⟩

    let μ : FinDist (Word n) :=
      { p := fun w => if w ∈ S then (1 : ℝ) / (S.card : ℝ) else 0
        nonneg := fun w => by split_ifs <;> positivity
        sum_eq_one := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
          exact mul_one_div_cancel hS_pos.ne' }
    have hμ_ent : μ.ent = Real.log (S.card : ℝ) := by
      unfold FinDist.ent
      have hterm : ∀ w : Word n,
          Real.negMulLog (μ.p w) = if w ∈ S then Real.log (S.card : ℝ) / (S.card : ℝ) else 0 := by
        intro w
        dsimp only [μ]
        split_ifs
        · rw [Real.negMulLog, one_div, Real.log_inv]
          ring
        · simp
      simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      field_simp [hS_pos.ne']
    have hμ_omission : ∀ i : Fin n, 1 - p ≤ (μ.map (fun w => w i)).p false := by
      intro i
      let x : α := (e i).val
      have htrue_set : S.filter (fun w => w i = true) = (F.filter (fun A => x ∈ A)).image enc := by
        ext w
        simp only [S, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨A, hAF, rfl⟩, hwi⟩
          refine ⟨A, ⟨hAF, ?_⟩, rfl⟩
          simpa [enc, x] using hwi
        · rintro ⟨A, ⟨hAF, hxA⟩, rfl⟩
          refine ⟨⟨A, hAF, rfl⟩, ?_⟩
          simpa [enc, x] using hxA
      have htrue_card : (S.filter (fun w => w i = true)).card = (F.filter (fun A => x ∈ A)).card := by
        rw [htrue_set]
        exact Finset.card_image_of_injOn (henc_inj.mono (by intro A hA; exact (Finset.mem_filter.mp hA).1))
      have hptrue : (μ.map (fun w => w i)).p true =
          ((F.filter (fun A => x ∈ A)).card : ℝ) / (F.card : ℝ) := by
        simp only [FinDist.map, μ]
        have hrew : ∀ w : Word n,
            (if w i = true then (if w ∈ S then (1 : ℝ) / (S.card : ℝ) else 0) else 0) =
            if w ∈ S.filter (fun w => w i = true) then (1 : ℝ) / (S.card : ℝ) else 0 := by
          intro w
          simp only [Finset.mem_filter]
          by_cases hwS : w ∈ S <;> by_cases hwi : w i = true <;> simp [hwS, hwi]
        simp_rw [hrew, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
          htrue_card, hS_card]
        ring
      have hcap : (μ.map (fun w => w i)).p true ≤ p := by
        rw [hptrue, div_le_iff₀ (by exact_mod_cast (by omega : 0 < F.card))]
        linarith [hno x]
      have hsum_bool : (μ.map (fun w => w i)).p false + (μ.map (fun w => w i)).p true = 1 := by
        have h := (μ.map (fun w => w i)).sum_eq_one
        rw [Fintype.sum_bool] at h
        linarith
      linarith
    have hunion_supp : ∀ w : Word n, w ∉ S → (unionDist μ).p w = 0 := by
      intro w hwS
      rw [unionDist_p]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      split_ifs with hxy
      · by_cases hx : x ∈ S
        · by_cases hy : y ∈ S
          · exfalso; exact hwS (hxy ▸ hS_closed x hx y hy)
          · simp [μ, hy]
        · simp [μ, hx]
      · rfl
    have hsum (g : Word n → ℝ) : ∑ w, μ.p w * g w = ∑ A ∈ F, g (enc A) / F.card := by
      simp only [μ, ite_mul, zero_mul, one_div, Finset.sum_ite_mem, Finset.univ_inter]
      rw [hS_card, Finset.sum_image henc_inj]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hmass (T : Finset α) (hT : T ∈ F) :
        (unionDist μ).p (enc T) = unionCount F T / (F.card : ℝ)^2 := by
      let g (x y : Word n) : ℝ := if bitOr x y = enc T then 1 else 0
      calc (unionDist μ).p (enc T) = ∑ x, μ.p x * (∑ y, μ.p y * g x y) := by
              rw [unionDist_p]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun y _ => by simp [g]
           _ = ∑ A ∈ F, ∑ B ∈ F, g (enc A) (enc B) / (F.card : ℝ) ^ 2 := by
              rw [hsum]
              refine Finset.sum_congr rfl fun A _ => ?_
              rw [hsum, Finset.sum_div]
              exact Finset.sum_congr rfl fun _ _ => by rw [div_div, sq]
           _ = unionCount F T / (F.card : ℝ) ^ 2 := by
              simp only [unionCount, multiplicity, Finset.card_filter, Nat.cast_sum, Finset.sum_div]
              refine Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun B hB => ?_
              have h : bitOr (enc A) (enc B) = enc T ↔ B ∪ A = T := by
                rw [bitOr_comm, henc_union]
                exact ⟨fun he => henc_inj (hclosed B hB A hA) hT he, fun he => congrArg enc he⟩
              simp only [g,h, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    have hrecv : (unionDist μ).ent = receiptEntropy F := by
      unfold FinDist.ent
      have hs : ∑ w ∈ S, Real.negMulLog ((unionDist μ).p w) =
          ∑ w, Real.negMulLog ((unionDist μ).p w) := by
        refine Finset.sum_subset (Finset.subset_univ S) fun w _ hw => ?_
        rw [hunion_supp w hw, Real.negMulLog_zero]
      rw [← hs, Finset.sum_image henc_inj]
      exact Finset.sum_congr rfl fun T hT => congrArg Real.negMulLog (hmass T hT)
    have h := universal_transfer μ hμ_omission
    rwa [hμ_ent,hS_card,hrecv] at h

theorem receipt_witness (F : Finset (Finset α)) (hn : F.Nonempty)
    (hc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    {p : ℝ} (ht : golden * receiptEntropy F < (1 - p) * Real.log F.card) :
    ∃ x : α, p * (F.card : ℝ) < ((F.filter fun A => x ∈ A).card : ℝ) := by
  by_contra! h
  exact ht.not_ge (receipt_bound F hn hc h)

theorem receipt_half (F : Finset (Finset α)) (hn : 1 < F.card)
    (hc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (ht : receiptEntropy F ≤ (4 / 5 : ℝ) * Real.log F.card) :
    ∃ x : α, (1 / 2 : ℝ) * F.card < ((F.filter fun A => x ∈ A).card : ℝ) := by
  have hp := Real.log_pos (show (1:ℝ) < F.card by exact_mod_cast hn)
  apply receipt_witness F (Finset.card_pos.mp (by omega)) hc
  have h := mul_le_mul_of_nonneg_left ht (show 0 ≤ golden by linarith [golden_bounds.1])
  linarith only [h,hp,mul_lt_mul_of_pos_right golden_bounds.2 hp]

theorem receipt_two_fifths (F : Finset (Finset α)) (hn : 1 < F.card)
    (hc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (ht : receiptEntropy F ≤ (24 / 25 : ℝ) * Real.log F.card) :
    ∃ x : α, (2 / 5 : ℝ) * F.card < ((F.filter fun A => x ∈ A).card : ℝ) := by
  have hp := Real.log_pos (show (1:ℝ) < F.card by exact_mod_cast hn)
  apply receipt_witness F (Finset.card_pos.mp (by omega)) hc
  have h := mul_le_mul_of_nonneg_left ht (show 0 ≤ golden by linarith [golden_bounds.1])
  linarith only [h,hp,mul_lt_mul_of_pos_right golden_bounds.2 hp]

end FranklUnionClosedEntropy

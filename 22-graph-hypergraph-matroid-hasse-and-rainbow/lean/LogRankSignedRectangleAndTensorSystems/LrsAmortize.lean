import LogRankSignedRectangleAndTensorSystems.LrsNisanWigderson
import LogRankSignedRectangleAndTensorSystems.LrsDimension

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y : Type} {M : Matrix X Y ℝ} {t : ℕ}

-- Each phase either halves the rank or saves a full factor of 2^(2^t)
-- in area. Charge these outcomes to the sum of the two budgets.
theorem phase_budget (h : Binary M) (large : Hereditary M t) (N m k : ℕ)
    {A : Finset X} {B : Finset Y} (budget : m+k ≤ N)
    (hr : (block M A B).rank ≤ 2^m) (hv : A.card * B.card < (2^(2^t))^k) :
    Can M A B (2 + N*(4*t+2)) := by
  induction N generalizing m k A B with
  | zero =>
    have hm : m = 0 := by omega
    rw [hm,pow_zero] at hr
    exact (block_linear h).mono (Finset.Subset.refl _) (Finset.Subset.refl _) (by omega)
  | succ N ih =>
    cases m with
    | zero =>
      rw [pow_zero] at hr
      exact (block_linear h).mono (Finset.Subset.refl _) (Finset.Subset.refl _) (by omega)
    | succ m =>
      cases k with
      | zero =>
        rw [pow_zero, Nat.lt_one_iff, mul_eq_zero, Finset.card_eq_zero, Finset.card_eq_zero] at hv
        exact Can.empty hv
      | succ k =>
        let c := 2 + N*(4*t+2)
        have step : ∀ u ⊆ A, ∀ v ⊆ B, Shrinks M u v (2^t+1) (2^t) c := by
          intro u hu v hv'
          apply one_removal ((block_mono M hu hv').trans hr) (large u v)
          intro i hi j hj rank
          apply ih m (k+1) (by omega)
          · rw [pow_succ] at rank
            omega
          · exact (Nat.mul_le_mul (Finset.card_le_card (hi.trans hu))
              (Finset.card_le_card (hj.trans hv'))).trans_lt hv
        obtain ⟨a,ha,b,hb,save,doneOutside⟩ :=
          square_savings (halve_area step) t A (Finset.Subset.refl _) B (Finset.Subset.refl _)
        rw [one_mul] at save
        rw [pow_succ'] at hv
        have rem := ih (m+1) k (by omega) ((block_mono M ha hb).trans hr)
          (Nat.lt_of_mul_lt_mul_left (save.trans_lt hv))
        have finish : Outside M a b ∅ ∅ (c+2*t+2*t) :=
          fun _ h₁ _ h₂ _ => rem.mono h₁ h₂ (by unfold c; omega)
        have all := (doneOutside.join finish) A (Finset.Subset.refl _) B
          (Finset.Subset.refl _) (by simp)
        apply all.mono (Finset.Subset.refl _) (Finset.Subset.refl _)
        unfold c
        rw [Nat.succ_mul N]
        omega

theorem nisan_wigderson_hereditary [Fintype X] [Fintype Y] (h : Binary M)
    (large : Hereditary M t) :
    D M ≤ 2 + (3*Nat.clog 2 M.rank+3)*(4*t+2) := by
  obtain ⟨a,f,ha,hf,ef⟩ := representatives M.row
  obtain ⟨b,g,hb,hg,eg⟩ := representatives M.col
  have size := Nat.mul_le_mul (ha.trans (hereditary_row_count h large))
    (hb.trans (hereditary_col_count h large))
  rw [← pow_add] at size
  let m := Nat.clog 2 M.rank
  have big : 1 < 2^(2^t) := one_lt_pow₀ (by decide) (by positivity)
  have vol : a.card*b.card < (2^(2^t))^(m+1+(m+1)+1) :=
    size.trans_lt (Nat.pow_lt_pow_right big (Nat.lt_succ_self _))
  have rank := (block_le M a b).trans (Nat.le_pow_clog (by decide : 1 < 2) _)
  have solve := phase_budget h large (3*m+3) m _ (by unfold m; omega) rank vol
  apply D_le
  apply solve.pull f g (fun i _ => hf i) (fun j _ => hg j)
  intro x _ y _
  exact ((congrFun (ef x) (g y)).trans (congrFun (eg y) x)).symm

end LogRankSignedRectangleAndTensorSystems

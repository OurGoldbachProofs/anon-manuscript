import CondensedDeepExt.C3FlagCost
import CondensedDeep.IdentityCubic

noncomputable section
namespace CondensedDeepExt.C3Fixed

open CondensedDeep CondensedDeep.Grass Module
open CondensedAnalytic.OperatorIdeals.C3
open scoped Classical

/-- Bounds on signed transfer coefficients, uniform over all sufficiently large fields. -/
def Budget (Q r w : ℕ) (a : ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ q : ℕ, Q ≤ q → ∃ c d : ℕ → ℕ → ℝ,
    C3Flag.Transfers q r c d ∧ ∀ l ≤ r, ∀ t ≤ l,
      (q:ℝ)^(2*(l:ℝ)*(2*r-l)-a*t*(2*r-2*l+t)) * |c l t| ≤ B * (q:ℝ)^w

variable {Q r w : ℕ} {a : ℝ}

theorem uniform (ha : Tensor.expn < 2-a) (h : Budget Q r w a) :
    ∃ K : ℝ, ∀ {q : ℕ} [Fact q.Prime], 11 ≤ q → Q ≤ q →
      ∀ A : (Fin (r^2+w) → ZMod q) → Module.End (ZMod q) (Fin (2*r) → ZMod q),
      HalfCost (fun i j => ((invariantSpaces r (A i-A j)).card:ℝ) /
        Fintype.card (Spaces q (Fin (2*r) → ZMod q) r)) (K * (q:ℝ)^(r^2+w+w+1)) := by
  obtain ⟨C,hC,hs⟩ := Tensor.tensor a ha
  obtain ⟨B,hB,h⟩ := h
  refine ⟨((r:ℝ)+1)^2 * (Feedback.lead r C * B),?_⟩
  intro q _ hq hQ A
  obtain ⟨c,d,hcd,hb⟩ := h q hQ
  have hp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hc (l : ℕ) (hl : l ≤ r) (t : ℕ) (ht : t ≤ l) :
      (q:ℝ)^(2*(l:ℝ)*(2*r-l)-a*t*(2*r-2*l+t)+1) * |c l t| ≤ B * (q:ℝ)^((w:ℝ)+1) := by
    rw [Real.rpow_add hp, Real.rpow_add hp, Real.rpow_natCast, Real.rpow_one,
      mul_right_comm]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hb l hl t ht) hp.le
  have hd : finrank (ZMod q) (Fin (2*r) → ZMod q) = 2*r := by simp
  have hz := C3Flag.leading (a := a) (w := (w:ℝ)) hC hs hq hd A hcd hB hc
  have he : Fintype.card (Fin (r^2+w) → ZMod q) = q^(r^2+w) := by simp [ZMod.card]
  rw [he,Nat.cast_pow,Real.rpow_add hp,Real.rpow_natCast,Real.rpow_one] at hz
  refine hz.mono (le_of_eq ?_)
  rw [pow_succ (q:ℝ) (r^2+w+w),pow_add _ (r^2+w)]
  ring

def Certificate : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ q : ℕ, 11 ≤ q → ∃ c d : ℕ → ℕ → ℝ,
    C3Flag.Transfers q 36 c d ∧ ∀ l : ℕ, l ≤ 36 → ∀ t ≤ l,
      (q:ℝ)^(2*(l:ℝ)*(72-l)-(7/18:ℝ)*t*(72-2*l+t)) * |c l t| ≤ B * (q:ℝ)^2019

lemma certified (h : Certificate) : Budget 11 36 2019 (7/18) := by
  unfold Certificate at h
  unfold Budget
  norm_num only [Nat.cast_ofNat,show (2:ℝ)*36=72 by norm_num]
  exact h

end CondensedDeepExt.C3Fixed

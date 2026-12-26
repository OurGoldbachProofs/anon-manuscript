module

public import GRHDeepExt.APGapTail
public import GRHDeep.GapMoments

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeepExt
noncomputable section
open GRHPillars GRHDeep GRHApplications Real Finset
open scoped Classical

namespace APGap
variable {q a p : ℕ} {X : ℝ}

/-- A scale at which every reduced progression has another prime after X. -/
def cutoff (q : ℕ) (X : ℝ) := 2*X + 10^42 * (q.totient:ℝ)^2 * log (3*X)^2

lemma lower (q : ℕ) (X : ℝ) : 2*X ≤ cutoff q X :=
  le_add_of_nonneg_right (by positivity)

lemma log_bound (hx : 4 ≤ X) (hqx : (q:ℝ) ≤ X) {y : ℝ} (hy : 0 < y)
    (hu : y ≤ X + 2*cutoff q X) : log (3*y) ≤ 50 * log (3*X) := by
  have h : 10 ≤ 3*X := by linarith
  have hl := one_le_log (show 4 ≤ 3*X by linarith)
  have h0 : 0 < X := by linarith
  have hl' := log_le_self (show 0 ≤ 3*X by positivity)
  have ht := (Nat.cast_le.mpr (Nat.totient_le q)).trans hqx
  have hb : 10^42 * (q.totient:ℝ)^2 * log (3*X)^2 ≤ (3*X)^46 := by
    calc
      _ ≤ (3*X)^42 * (3*X)^2 * (3*X)^2 := by gcongr; linarith
      _ = _ := by ring
  have hs := le_self_pow₀ (show 1 ≤ 3*X by linarith) (by decide : (46:ℕ) ≠ 0)
  have htop : 3*y ≤ (3*X)^50 := by
    unfold cutoff at hu
    calc
      _ ≤ (3*X)^48 := by
        have hh : 12 ≤ (3*X)^2 := by nlinarith
        have hh' := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (3*X)^46)
        rw [show (3*X)^48 = (3*X)^46*(3*X)^2 by ring]
        linarith only [hu, hb, hs, hh', h0]
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  simpa only [log_pow,Nat.cast_ofNat] using log_le_log (by positivity) htop

lemma bound (hg : PrimitiveGRH) (hx : 4 ≤ X) (hq : 1 ≤ q) (hqX : (q:ℝ) ≤ X)
    (ha : a ∈ reduced q) (hp : p ∈ apLeft q a X) : (apGap q a p : ℝ) ≤ 2*cutoff q X := by
  let : NeZero q := ⟨by omega⟩
  let Y := cutoff q X
  have hy : 2*X ≤ Y := lower q X
  have hy8 : 8 ≤ Y := by linarith
  have hm := Smooth.missing_mass hg hy8 (by linarith : (q:ℝ) ≤ Y)
    (by linarith : X ≤ Y/2) (le_refl (2*Y))
  have he : ∃ r : ℕ, r.Prime ∧ r % q = a % q ∧ X < r ∧ (r:ℝ) ≤ 2*Y := by
    by_contra hn
    have ha' : a ∈ Linnik.missing q X (2*Y) := mem_filter.mpr
      ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2,hn⟩
    have hc : (1:ℝ) ≤ (Linnik.missing q X (2*Y)).card := by
      exact_mod_cast card_pos.mpr ⟨a,ha'⟩
    have hl : Sharp.L Y ≤ 50 * log (3*X) := log_bound hx hqX (by linarith)
      (by change Y ≤ X+2*Y; linarith)
    have hl0 := Sharp.one_L hy8
    have hh : Y ≤ 10^37 * (50 * log (3*X))^2 * (q.totient:ℝ)^2 :=
      (le_mul_of_one_le_left (by linarith) hc).trans (hm.trans (by gcongr))
    unfold Y cutoff at hh
    linarith only [hh,hx, show 0 ≤ (q.totient:ℝ)^2 * log (3*X)^2 by positivity]
  obtain ⟨r,hr,he,hl,hu⟩ := he
  have hpr : p < r := Nat.cast_lt.mp (((Nat.le_floor_iff (by linarith : 0 ≤ X)).mp
    (mem_Icc.mp (mem_filter.mp hp).1).2).trans_lt hl)
  exact (Nat.cast_le.mpr ((Nat.le_add_right _ _).trans (gap_le hpr hr he))).trans hu

lemma layers (hg : PrimitiveGRH) (hx : 4 ≤ X) (hq : 1 ≤ q) (hqX : (q:ℝ) ≤ X) :
    (∑ a ∈ reduced q, ∑ p ∈ apLeft q a X, (apGap q a p:ℝ)^2) =
      ∑ j ∈ Icc 1 ⌊2*cutoff q X⌋₊,
        (∑ a ∈ reduced q, ((apLong q a X j).card:ℝ)) * (2*(j:ℝ)-1) := by
  trans ∑ a ∈ reduced q, ∑ j ∈ Icc 1 ⌊2*cutoff q X⌋₊,
      ((apLong q a X j).card:ℝ) * (2*(j:ℝ)-1)
  · refine sum_congr rfl fun a ha => ?_
    trans ∑ p ∈ apLeft q a X, ∑ j ∈ Icc 1 ⌊2*cutoff q X⌋₊,
        if (j:ℝ) ≤ apGap q a p then 2*(j:ℝ)-1 else 0
    · exact sum_congr rfl fun p hp => Gap.square_layers (Nat.le_floor (bound hg hx hq hqX ha hp))
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  rw [sum_comm]
  exact sum_congr rfl fun j _ => (sum_mul _ _ _).symm

end APGap

open APGap

set_option maxHeartbeats 800000 in
/-- Sum over all reduced classes including the full gap starting at the last
prime in each class. The second term accounts for very long terminal gaps. -/
theorem ap_gap_second_moment (hg : PrimitiveGRH) (X : ℝ) (q : ℕ) (hx : 4 ≤ X)
    (hq : 1 ≤ q) (hqX : (q:ℝ) ≤ X) :
    (∑ a ∈ reduced q, ∑ p ∈ apLeft q a X, (apGap q a p:ℝ)^2) ≤
      10^50 * (q.totient:ℝ)^2 * X * log (3*X)^3 +
      4 * 10^89 * (q.totient:ℝ)^4 * log (3*X)^4 := by
  let Y := cutoff q X
  let A := 10^47 * (q.totient:ℝ)^2 * log (3*X)^2
  have h0 : 0 < X := by linarith
  have hY : 2*X ≤ Y := lower q X
  have hY0 : 0 < Y := by linarith
  have hl := one_le_log (show 4 ≤ 3*X by linarith)
  have hA : 0 ≤ A := by unfold A; positivity
  have hharm : (harmonic ⌊2*Y⌋₊:ℝ) ≤ 50 * log (3*X) :=
    (Gap.harmonic_bound (by linarith)).trans
      (APGap.log_bound hx hqX (by positivity) (le_add_of_nonneg_left h0.le))
  rw [layers hg hx hq hqX]
  calc
    _ ≤ 2*A * (X * (harmonic ⌊2*Y⌋₊:ℝ) + ⌊2*Y⌋₊) := by
      have he : (⌊2*Y⌋₊ : ℝ) = ∑ _j ∈ Icc 1 ⌊2*Y⌋₊, (1:ℝ) := by simp [Nat.card_Icc]
      rw [harmonic_eq_sum_Icc,he]
      push_cast
      rw [mul_sum,← sum_add_distrib,mul_sum]
      refine sum_le_sum fun j hj => ?_
      have hj1 : (1:ℝ) ≤ j := by exact_mod_cast (mem_Icc.mp hj).1
      have hj0 : (0:ℝ) < j := by linarith
      have hjy : (j:ℝ) ≤ 2*Y := (Nat.le_floor_iff (by positivity)).mp (mem_Icc.mp hj).2
      have hb : (∑ a ∈ reduced q, ((apLong q a X j).card:ℝ)) * (j:ℝ)^2 ≤ A*(X+j) := by
        have hlog := APGap.log_bound hx hqX (show 0 < X+j by positivity)
          (add_le_add_right hjy X)
        have hl0 := log_nonneg (show 1 ≤ 3*(X+j) by linarith)
        refine (ap_gap_tail hg X j q hx hq hqX hj1).trans ?_
        calc
          _ ≤ 10^43*(q.totient:ℝ)^2*(X+j)*(50*log (3*X))^2 := by gcongr
          _ ≤ _ := by
            unfold A
            linarith only [show 0 ≤ (q.totient:ℝ)^2*(X+j)*log (3*X)^2 by positivity]
      calc
        _ ≤ (∑ a ∈ reduced q, ((apLong q a X j).card:ℝ)) * (2*(j:ℝ)) :=
          mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (sum_nonneg fun _ _ => Nat.cast_nonneg _)
        _ = 2 * ((∑ a ∈ reduced q, ((apLong q a X j).card:ℝ)) * (j:ℝ)^2) * (j:ℝ)⁻¹ := by
          field_simp
        _ ≤ 2 * (A*(X+j)) * (j:ℝ)⁻¹ := by gcongr
        _ = _ := by field_simp
    _ ≤ 2*A * (X * (50*log (3*X)) + 2*Y) := by
      have := Nat.floor_le (by positivity : 0 ≤ 2*Y)
      gcongr
    _ ≤ _ := by
      unfold Y cutoff A
      have hz := mul_le_mul_of_nonneg_left hl
        (show 0 ≤ (q.totient:ℝ)^2 * X * log (3*X)^2 by positivity)
      linarith only [hz,show 0 ≤ (q.totient:ℝ)^2 * X * log (3*X)^2 by positivity]

end
end GRHDeepExt

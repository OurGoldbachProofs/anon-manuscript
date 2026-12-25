import CondensedDeep.UpperRows
import CondensedDeep.UpperVote

/-! Two exact rational price certificates. -/
noncomputable section

namespace CondensedDeep
open CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total

set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

variable {P Q a L : ℝ}
variable {I : Type} [DecidableEq I] {u : I → ℝ} {s : Finset I}
variable {U : ℝ}

structure Band where
  density : ℝ
  portion : ℝ
  fee : ℝ
  cap : ℝ
  tail : ℝ
  cost : ℝ
  dens_pos : 0 < density
  fee_pos : 0 < fee
  cap_pos : 0 < cap
  tail_pos : 0 < tail
  tail_le : tail ≤ 1
  cost_pos : 0 < cost
  tail_cost : tail^2 ≤ cost^3
  charge : 100002/100000 ≤ fee^3*(15*density^2)^2
  cap_cube : 1-gainRate*portion ≤ cap^3
  fee_bound : fee*(1+cap+cap^2) ≤ gainRate*(119/100)*(1-cost)
  strict : 1-gainRate*portion*tail^2 < discount^6

def lowBand : Band := by
  refine ⟨1793/1000,176/1000,755/10000,988/1000,30/1000,97/1000,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> norm_num [gainRate,discount]

def highBand : Band := by
  refine ⟨1754/1000,276/1000,7775/100000,981/1000,22/1000,79/1000,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> norm_num [gainRate,discount]

lemma pick_band (hp : 0 < P) {W : ℝ} (hlo : 55/1000*P^2 ≤ W)
    (hhi : W ≤ 111/1000*P^2) :
    ∃ B : Band, B.portion*P^2 ≤ W*B.density^2 ∧
      W*P^2*B.density ≤ W*P^2*(2-1/80)-2001/1000*W^2-12/10000*P^4 := by
  rcases le_total W (9/100*P^2) with h|h
  · refine ⟨lowBand,?_,?_⟩
    · norm_num [lowBand]
      linarith only [hlo,sq_pos_of_pos hp]
    norm_num [lowBand]
    linarith only [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr h),
      mul_le_mul_of_nonneg_right h (sq_nonneg P),show 0 < P^4 by positivity]
  refine ⟨highBand,?_,?_⟩
  · norm_num [highBand]
    linarith only [h,sq_pos_of_pos hp]
  norm_num [highBand]
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hhi),
    mul_le_mul_of_nonneg_right hhi (sq_nonneg P),show 0 < P^4 by positivity]

lemma count_choices (hp : 0 < P) (hu : 0 < U) (hs : U ≤ 74/10000*P^2) :
    ∃ k : ℕ, 55/1000*P^2 ≤ (↑(15*k):ℝ)*U ∧ (↑(15*k):ℝ)*U ≤ 111/1000*P^2 := by
  let x := 55/1000*P^2/(15*U)
  let k := ⌈x⌉₊
  have hk := (div_le_iff₀ (show 0 < 15*U by positivity)).mp (Nat.le_ceil x)
  have hk' := Nat.ceil_lt_add_one (show 0 ≤ x by unfold x; positivity)
  have hk'' : ((k:ℝ)-1)*(15*U) < 55/1000*P^2 :=
    (lt_div_iff₀ (by positivity)).mp (by change (k:ℝ)-1 < x; unfold k; linarith only [hk'])
  refine ⟨k,?_,?_⟩
  · push_cast
    unfold k
    linarith only [hk]
  push_cast
  rcases le_or_gt k 1 with he|he
  · have h₁ : (k:ℝ) ≤ 1 := by exact_mod_cast he
    linarith only [hs,mul_le_mul_of_nonneg_right h₁ hu.le]
  have h₂ : (2:ℝ) ≤ k := by exact_mod_cast he
  linarith only [hk'',mul_le_mul_of_nonneg_right h₂ hu.le,sq_pos_of_pos hp]

lemma Profile.purchase (h : Profile u s L P U) :
    ∃ (k : ℕ) (p : Finset I) (B : Band), p ⊆ s ∧ p.card = 15*k ∧
      B.portion*U ≤ mass u p ∧
      15*k*B.density^2*U^2 ≤ P^2*mass u p := by
  have hp := h.positive
  have hu := h.active
  obtain ⟨k,hlo,hhi⟩ := count_choices hp hu h.small
  obtain ⟨B,hb,hc⟩ := pick_band hp hlo hhi
  obtain ⟨p,hp',hcard,hpaid⟩ := h.top _ hhi
  have hsize : (0:ℝ) < (↑(15*k):ℝ) :=
    pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hlo) hu.le
  have hsum : (↑(15*k):ℝ)*U*B.density ≤ P*total u p := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
    linarith only [hc,hpaid]
  have hd := B.dens_pos
  have hg := pow_le_pow_left₀ (by positivity : 0 ≤ (↑(15*k):ℝ)*U*B.density) hsum 2
  have hcs : (total u p)^2 ≤ (↑(15*k):ℝ)*mass u p := by
    have hh := sq_sum_le_card_mul_sum_sq (s := p) (f := fun i => Real.sqrt (u i))
    simp only [Real.sq_sqrt (h.nonneg _),hcard] at hh
    exact hh
  have hc' : (↑(15*k):ℝ)*B.density^2*U^2 ≤ P^2*mass u p := by
    apply le_of_mul_le_mul_right _ hsize
    linarith only [hg,mul_le_mul_of_nonneg_left hcs (sq_nonneg P)]
  refine ⟨k,p,B,hp',hcard,?_,by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hc'⟩
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  linarith only [hc',mul_le_mul_of_nonneg_right hb hu.le]

end CondensedDeep

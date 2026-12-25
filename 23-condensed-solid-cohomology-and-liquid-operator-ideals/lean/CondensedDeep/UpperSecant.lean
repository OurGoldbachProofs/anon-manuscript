import CondensedAnalytic.OperatorIdeals.C1

/-! Simultaneous pricing of all initial segments by a variable budget. -/
noncomputable section

namespace CondensedDeep
open CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total

set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

variable {P Q a L : ℝ}

/-- Exact remainder with the midpoint in the denominator. -/
lemma midpoint_remainder (hp : 0 < P) (hq : 0 ≤ Q) (hle : Q ≤ P) :
    (P-Q)^4 ≤ (potential P - potential Q)^3 *
      (27/16 * (P^2-Q^2) - 3/8*(P-Q)^3/(P+Q)) := by
  have hv := root_nn hq
  let d := root P - root Q
  have hd : 0 ≤ d := sub_nonneg.mpr (root_mono hq hle)
  have he : P = (d+root Q)^3 := by simp [d,root_cube hp.le]
  have he' : Q = (root Q)^3 := (root_cube hq).symm
  have hu' : root P = d+root Q := by unfold d; ring
  unfold potential
  rw [mul_sub,← mul_div_assoc,le_sub_comm,div_le_iff₀ (add_pos_of_pos_of_nonneg hp hq)]
  generalize root P = u at *
  generalize root Q = v at *
  rw [he,he',hu',← sub_nonneg]
  ring_nf
  positivity

lemma supported_remainder (hp : 0 < P) (hq : 0 ≤ Q) (hle : Q ≤ P) (z : ℝ) :
    (P-Q)^4 ≤ (potential P - potential Q)^3 *
      ((27/16 + 3/8*z^2) * (P^2-Q^2) - 3/4*z*(P-Q)^2) := by
  refine (midpoint_remainder hp hq hle).trans (mul_le_mul_of_nonneg_left ?_
    (pow_nonneg (sub_nonneg.mpr (potential_mono hq hle)) _))
  rw [sub_le_comm,le_div_iff₀ (add_pos_of_pos_of_nonneg hp hq)]
  linarith only [mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg ((P-Q)-z*(P+Q)))]

/-- Duality lemma for two arbitrary monotone budgets, homogeneous in the price scale. -/
lemma budget_step {c d : ℝ} (hl : 0 ≤ L) (ha : 0 < a) (hc : 0 ≤ c)
    (he : a^2 ≤ c^3 * d) :
    4*L^3*a ≤ 3*L^4*c*(root a)^2 + d := by
  have hD := (pos_of_mul_pos_right ((sq_pos_of_pos ha).trans_le he) (pow_nonneg hc _)).le
  have h6 : (root a)^6 = a^2 := by rw [show 6 = 3*2 by decide,pow_mul,root_cube ha.le]
  have hy : (L^3*a)^4 ≤ (L^4*c*(root a)^2)^3*d := by
    calc
      _ = L^12*a^2*a^2 := by ring
      _ ≤ L^12*a^2*(c^3*d) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = L^12*(root a)^6*(c^3*d) := by rw [h6]
      _ = _ := by ring
  linarith only [quartic (by positivity) hD (by positivity) hy]

variable {I : Type} [DecidableEq I] {u : I → ℝ} {s : Finset I}

def OverBudget (u : I → ℝ) (s : Finset I) (L b : ℝ) (F : ℝ → ℝ) :=
  ∀ t ⊆ s, t.Nonempty → L * (F (total u s) - F (total u (s \ t))) < b + pay u t

theorem price_dual {F D : ℝ → ℝ} (hF : ∀ x y : ℝ, 0 ≤ y → y < x → F y ≤ F x)
    (hzero : D 0 = 0) (z : ℝ)
    (hD : ∀ x y : ℝ, 0 ≤ y → y < x →
      (x-y)^4 ≤ (F x-F y)^3 * (D x-D y-z*(x-y)^2))
    (hu : ∀ i, 0 ≤ u i) (hl : 0 < L) (s : Finset I)
    (hp : ∀ i ∈ s, 0 < u i) {M b : ℝ} (hb : 0 ≤ b)
    (hm : ∀ i ∈ s, root (u i) ≤ M) (hh : OverBudget u s L b F) :
    (L^3+z) * mass u s ≤ D (total u s) + 3*L^3*b*M^2 := by
  induction s using Finset.induction_on_max_value (fun i => root (u i)) generalizing M b with
  | empty =>
    simp only [mass,total,sum_empty,mul_zero,hzero,zero_add]
    positivity
  | insert i s hi hmax ih =>
    let δ := F (total u (insert i s)) - F (total u s)
    let b' := b + root (u i) - L*δ
    have hz : 0 < b' := by
      have hv := hh {i} (by simp) (by simp)
      rw [sdiff_singleton_eq_erase,erase_insert hi,pay,sum_singleton] at hv
      exact sub_pos.mpr hv
    have hn : OverBudget u s L b' F := by
      intro t ht hne
      have hd : insert i s \ insert i t = s \ t := by
        ext j
        by_cases hj : j = i
        · subst j; simp [hi]
        simp [hj]
      have hit : i ∉ t := fun h => hi (ht h)
      have hv := hh (insert i t) (insert_subset_insert i ht) (insert_nonempty ..)
      rw [hd,show pay u (insert i t) = root (u i) + pay u t from sum_insert hit] at hv
      unfold b' δ
      linarith only [hv]
    have hk := ih (fun j hj => hp j (mem_insert_of_mem hj)) hz.le hmax hn
    have hq := total_nn u s
    have hpi := hp i (mem_insert_self ..)
    have ht : total u (insert i s) - total u s = Real.sqrt (u i) :=
      sub_eq_iff_eq_add.mpr (sum_insert hi)
    have hlt : total u s < total u (insert i s) :=
      sub_pos.mp (ht.symm ▸ Real.sqrt_pos.mpr hpi)
    have hd := hD _ _ hq hlt
    rw [ht,show 4 = 2*2 by decide,pow_mul,Real.sq_sqrt (hu i)] at hd
    have hw := budget_step hl.le hpi (sub_nonneg.mpr (hF _ _ hq hlt)) hd
    have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (root_nn (hu i))
      (hm i (mem_insert_self ..)) 2) (show 0 ≤ 3*L^3*b by positivity)
    rw [show mass u (insert i s) = u i + mass u s from sum_insert hi]
    unfold b' δ at hk
    linarith only [hw,hk,he,congrArg (fun x => L^3*x) (root_cube (hu i))]

theorem bad_sharp {z : ℝ} (hu : ∀ i, 0 ≤ u i) (hl : 0 < L) (hh : Bad u s L 0) :
    (L^3+3/4*z) * mass u s ≤ (27/16+3/8*z^2)*(total u s)^2 := by
  let D (x : ℝ) := (27/16+3/8*z^2)*x^2
  have hD (x y : ℝ) (hy : 0 ≤ y) (hlt : y < x) :
      (x-y)^4 ≤ (potential x-potential y)^3 * (D x-D y-3/4*z*(x-y)^2) := by
    unfold D
    rw [← mul_sub]
    exact supported_remainder (lt_of_le_of_lt hy hlt) hy hlt.le z
  obtain ⟨M,hM⟩ := (s.finite_toSet.image (fun i => root (u i))).bddAbove
  have hk := price_dual (fun _ _ hy h => potential_mono hy h.le)
    (show D 0 = 0 by simp [D]) _ hD hu hl s (positive_of_bad hu hl hh)
    (le_refl (0:ℝ)) (fun i hi => hM ⟨i,hi,rfl⟩) hh
  simpa only [mul_zero,zero_mul,add_zero] using hk

theorem bad_defect (hu : ∀ i, 0 ≤ u i) (hm : 0 < mass u s) (hl : 0 < L)
    (hh : Bad u s L 0) :
    L^3 * mass u s * (total u s)^2 + 3/8*(mass u s)^2 ≤ 27/16*(total u s)^4 := by
  have hp := total_pos hu hm
  have h := bad_sharp (z := mass u s/(total u s)^2) hu hl hh
  field_simp at h
  linarith only [h]

end CondensedDeep

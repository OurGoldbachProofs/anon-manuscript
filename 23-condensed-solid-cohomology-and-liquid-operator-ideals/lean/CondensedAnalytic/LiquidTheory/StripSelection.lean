import CondensedAnalytic.LiquidTheory.StripScalar

/-! A subset of rows or columns can always be removed at the cost
paid by the change in the product potential. -/
noncomputable section
open Finset
open scoped Classical
namespace CondensedAnalytic.LiquidTheory.Price
variable {a b x y z t P Q L : ℝ}
variable {I J : Type} {s t : Finset I}
  {u : I → ℝ} {v : J → ℝ}

def pay (u : I → ℝ) (s : Finset I) := ∑ i ∈ s, root (u i)
def total (u : I → ℝ) (s : Finset I) := ∑ i ∈ s, Real.sqrt (u i)
def credit (u : I → ℝ) (s : Finset I) := potential (total u s)
def mass (u : I → ℝ) (s : Finset I) := ∑ i ∈ s, u i

lemma pay_nn (hu : ∀ i, 0 ≤ u i) (s : Finset I) : 0 ≤ pay u s :=
  sum_nonneg fun i _ => root_nn (hu i)
lemma total_nn (u : I → ℝ) (s : Finset I) : 0 ≤ total u s :=
  sum_nonneg fun _ _ => Real.sqrt_nonneg _
lemma credit_nn (u : I → ℝ) (s : Finset I) : 0 ≤ credit u s := potential_nn _
lemma mass_nn (hu : ∀ i, 0 ≤ u i) (s : Finset I) : 0 ≤ mass u s :=
  sum_nonneg fun i _ => hu i

lemma credit_split (u : I → ℝ) (s t : Finset I) (h : t ⊆ s) : credit u t ≤ credit u s :=
  potential_mono (total_nn _ _) (sum_le_sum_of_subset_of_nonneg h fun _ _ _ => Real.sqrt_nonneg _)

variable [DecidableEq I]

def Bad (u : I → ℝ) (s : Finset I) (L b : ℝ) :=
  ∀ t ⊆ s, t.Nonempty → L * (credit u s - credit u (s \ t)) < b + pay u t

theorem bad_bound (hu : ∀ i, 0 ≤ u i) (hL : 0 < L) (s : Finset I)
    (hs : s.Nonempty) (hu' : ∀ i ∈ s, 0 < u i) {M b : ℝ} (hb : 0 ≤ b) (hm : ∀ i ∈ s, root (u i) ≤ M)
    (hh : Bad u s L b) :
    L^3 * mass u s < 27/16 * (total u s)^2 + 3*L^3*b*M^2 := by
  induction s using Finset.induction_on_max_value (fun i => root (u i)) generalizing M b with
  | empty => simp at hs
  | insert i s hi hmax ih =>
    let δ := credit u (insert i s) - credit u s
    let b' := b + root (u i) - L*δ
    have hz : 0 < b' := by
      have hv := hh {i} (by simp) (by simp)
      have he : insert i s \ {i} = s := by
        ext j
        by_cases hj : j = i
        · subst j; simp [hi]
        simp [hj]
      rw [he,pay,sum_singleton] at hv
      exact sub_pos.mpr hv
    have hnext : Bad u s L b' := by
      intro t ht ht'
      have he : insert i s \ insert i t = s \ t := by
        ext j
        by_cases hj : j = i
        · subst j; simp [hi]
        simp [hj]
      have hit : i ∉ t := fun h => hi (ht h)
      have hv := hh (insert i t) (insert_subset_insert i ht) (insert_nonempty ..)
      rw [he,show pay u (insert i t) = root (u i) + pay u t from sum_insert hit] at hv
      unfold b' δ
      linarith only [hv]
    have ht : total u (insert i s) = Real.sqrt (u i) + total u s := sum_insert hi
    have hw : 4*L^3*u i ≤ 3*L^4*δ*(root (u i))^2 +
        27/16*((total u (insert i s))^2-(total u s)^2) := slice hL.le (hu i) (total_nn _ _) ht
    have hsmall : L^3*mass u s <
        27/16*(total u s)^2 + 3*L^3*b'*(root (u i))^2 := by
      rcases s.eq_empty_or_nonempty with rfl|h
      · simp only [mass,total,sum_empty,mul_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
          zero_pow,zero_add]
        have h0 := root_pos (hu' i (mem_insert_self ..))
        positivity
      exact ih h (fun j hj => hu' j (mem_insert_of_mem hj)) hz.le hmax hnext
    have hm' := pow_le_pow_left₀ (root_nn (hu i)) (hm i (mem_insert_self ..)) 2
    have he := mul_le_mul_of_nonneg_left hm' (show 0 ≤ 3*L^3*b by positivity)
    rw [show mass u (insert i s) = u i + mass u s from sum_insert hi]
    unfold b' at hsmall
    have hh' := congrArg (fun z : ℝ => L^3*z) (root_cube (hu i))
    linarith only [hw,hsmall,he,hh']

omit [DecidableEq I] in
lemma total_pos (_hu : ∀ i, 0 ≤ u i) (hm : 0 < mass u s) : 0 < total u s := by
  have hh : ∃ i ∈ s, 0 < u i := by
    by_contra! hn
    exact hm.not_ge (sum_nonpos hn)
  obtain ⟨i,hi,hp⟩ := hh
  exact (Real.sqrt_pos.mpr hp).trans_le
    (single_le_sum (f := fun j => Real.sqrt (u j)) (fun _ _ => Real.sqrt_nonneg _) hi)

lemma ratio_bound (hu : ∀ i, 0 ≤ u i) (hs : s.Nonempty) (hL : 0 < L)
    (h : Bad u s L 0) :
    L^3 * mass u s < 27/16 * (total u s)^2 := by
  have hp (i) (hi : i ∈ s) : 0 < u i := by
    rcases (hu i).eq_or_lt with he|he
    · have hg := h {i} (singleton_subset_iff.mpr hi) (by simp)
      rw [pay,sum_singleton,← he,root_zero,zero_add] at hg
      exact False.elim (hg.not_ge (mul_nonneg hL.le (sub_nonneg.mpr
        (credit_split _ _ _ sdiff_subset))))
    exact he
  obtain ⟨i,_,hi⟩ := exists_max_image s (fun i => root (u i)) hs
  simpa only [mul_zero,zero_mul,add_zero] using bad_bound hu hL s hs hp le_rfl hi h

theorem select (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hs : s.Nonempty)
    (l : Finset J) (he : (total u s)^2 * mass v l ≤ (total v l)^2 * mass u s) :
    ∃ t ⊆ s, t.Nonempty ∧ pay u t * root (mass v l) ≤
      K * (credit u s - credit u (s \ t)) * credit v l := by
  have hk : 0 < K := root_pos (by norm_num)
  rcases (mass_nn hv l).eq_or_lt with h|h
  · refine ⟨s,Subset.rfl,hs,?_⟩
    rw [← h,root_zero,mul_zero]
    exact mul_nonneg (mul_nonneg hk.le
      (sub_nonneg.mpr (credit_split _ _ _ sdiff_subset))) (credit_nn _ _)
  have hc : 0 < credit v l := pow_pos (root_pos (total_pos hv h)) 2
  have hr := root_pos h
  let L := K * credit v l / root (mass v l)
  have hl : 0 < L := div_pos (mul_pos hk hc) hr
  by_contra! hn
  have hb : Bad u s L 0 := by
    intro t ht ht'
    rw [zero_add,show L = _ from rfl,div_mul_eq_mul_div,div_lt_iff₀ hr,mul_right_comm K]
    exact hn t ht ht'
  have hh := ratio_bound hu hs hl hb
  have hK : K^3 = 27/16 := root_cube (by norm_num)
  have hC : (credit v l)^3 = (total v l)^2 := potential_cube (total_nn _ _)
  unfold L at hh
  rw [div_pow,mul_pow,hK,hC,root_cube h.le,div_mul_eq_mul_div,div_lt_iff₀ h] at hh
  linarith

end CondensedAnalytic.LiquidTheory.Price

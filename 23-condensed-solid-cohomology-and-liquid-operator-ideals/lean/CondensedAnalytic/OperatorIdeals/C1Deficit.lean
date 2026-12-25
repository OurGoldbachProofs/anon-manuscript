import CondensedAnalytic.OperatorIdeals.C1SelectGoal

/-! A strict secant deficit detects a large first weight. -/
noncomputable section
namespace CondensedAnalytic.OperatorIdeals.C1
open Finset CondensedAnalytic.LiquidTheory.Price
variable {P Q a L : ℝ}

lemma strict_secant (hP : 0 < P) (hQ : 0 ≤ Q) (hle : Q ≤ P) :
    (P-Q)^4 ≤ (potential P - potential Q)^3 *
      (27/16 * (P^2-Q^2) - (P-Q)^3/(1000*P)) := by
  have hv := root_nn hQ
  have hu := root_mono hQ hle
  let d := root P - root Q
  have hd : 0 ≤ d := sub_nonneg.mpr hu
  have hh : 0 < 1000*P := by positivity
  unfold potential
  rw [mul_sub,← mul_div_assoc,le_sub_comm,div_le_iff₀ hh]
  have he : P = (d+root Q)^3 := by simp [d,root_cube hP.le]
  have he' : Q = (root Q)^3 := (root_cube hQ).symm
  have hu' : root P = d+root Q := by unfold d; ring
  generalize root P = u at *
  generalize root Q = v at *
  rw [he,he',hu',← sub_nonneg]
  ring_nf
  positivity

lemma strict_slice (hL : 0 ≤ L) (ha : 0 ≤ a) (hP : 0 < P) (hQ : 0 ≤ Q)
    (he : P = Real.sqrt a + Q) :
    4*L^3*a ≤ 3*L^4*(potential P - potential Q)*(root a)^2 +
        (27/16*(P^2-Q^2) - (Real.sqrt a)^3/(1000*P)) := by
  have h : Q ≤ P := by rw [he]; exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
  let δ := potential P - potential Q
  let D := 27/16*(P^2-Q^2) - (Real.sqrt a)^3/(1000*P)
  have hd : 0 ≤ δ := sub_nonneg.mpr (potential_mono hQ h)
  have he' : P-Q = Real.sqrt a := by linarith
  have hs : a^2 ≤ δ^3*D := by
    have ht := strict_secant hP hQ h
    rw [he',show 4 = 2*2 by decide,pow_mul,Real.sq_sqrt ha] at ht
    exact ht
  have hD : 0 ≤ D := by
    rcases ha.eq_or_lt with h₀|hp
    · subst a
      simp at he
      rw [← he] at hQ
      unfold D
      simp [← he]
    exact (pos_of_mul_pos_right ((sq_pos_of_pos hp).trans_le hs) (pow_nonneg hd _)).le
  have hx := mul_le_mul_of_nonneg_left hs (show 0 ≤ L^12*a^2 by positivity)
  have hy : (L^3*a)^4 ≤ (L^4*δ*(root a)^2)^3*D := by
    have e : (root a)^6 = a^2 := by rw [show 6 = 3*2 from rfl,pow_mul,root_cube ha]
    calc
      _ = L^12*a^2*a^2 := by ring
      _ ≤ _ := hx
      _ = L^12*(root a)^6*(δ^3*D) := by rw [e]
      _ = _ := by ring
  have hw := quartic (by positivity) hD (by positivity) hy
  change _ ≤ 3*L^4*δ*(root a)^2+D
  linarith only [hw]

variable {I : Type} [DecidableEq I] {u : I → ℝ} {s : Finset I}
lemma positive_of_bad (hu : ∀ i, 0 ≤ u i) (hL : 0 < L) (h : Bad u s L 0)
    (i) (hi : i ∈ s) : 0 < u i := by
  rcases (hu i).eq_or_lt with he|he
  · have hg := h {i} (singleton_subset_iff.mpr hi) (by simp)
    rw [pay,sum_singleton,← he,root_zero,zero_add] at hg
    exact False.elim (hg.not_ge (mul_nonneg hL.le (sub_nonneg.mpr
        (credit_split _ _ _ sdiff_subset))))
  exact he

lemma first_deficit (hu : ∀ i, 0 ≤ u i) (hL : 0 < L) (h : Bad u s L 0)
    (hm : 0 < mass u s) :
    (mass u s)^3 ≤ (27/16 * (total u s)^2 - L^3*mass u s) * (1000*(total u s)^4) := by
  have hn : s.Nonempty := nonempty_of_ne_empty (by intro he; simp [he,mass] at hm)
  obtain ⟨i,hi,hmax⟩ := exists_max_image s u hn
  let t := s.erase i
  have hit : i ∉ t := notMem_erase _ _
  have he : insert i t = s := insert_erase hi
  have hpos := positive_of_bad hu hL h
  have hp := total_pos hu hm
  let δ := credit u s - credit u t
  let b := root (u i) - L*δ
  have hz : 0 < b := by
    have hv := h {i} (singleton_subset_iff.mpr hi) (by simp)
    rw [pay,sum_singleton,zero_add,sdiff_singleton_eq_erase] at hv
    exact sub_pos.mpr hv
  have hnext : Bad u t L b := by
    intro v hv hv'
    have hd : s \ insert i v = t \ v := by ext j; simp [t]; tauto
    have hiv : i ∉ v := fun h => hit (hv h)
    have hj := h (insert i v) (insert_subset hi (hv.trans (erase_subset ..))) (insert_nonempty ..)
    rw [hd,pay,sum_insert hiv,zero_add] at hj
    unfold b δ pay
    linarith only [hj]
  have ht : total u s = Real.sqrt (u i) + total u t := by
    rw [← he]
    exact sum_insert hit
  have hw := strict_slice hL.le (hu i) hp (total_nn _ t) ht
  have hsmall : L^3*mass u t < 27/16*(total u t)^2 + 3*L^3*b*(root (u i))^2 := by
    rcases t.eq_empty_or_nonempty with hh|hh
    · rw [hh]
      simp only [mass,total,sum_empty,mul_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
        zero_pow,zero_add]
      have hr := root_pos (hpos _ hi)
      positivity
    exact bad_bound hu hL t hh (fun j hj => hpos j (mem_of_mem_erase hj)) hz.le
      (fun j hj => root_mono (hu _) (hmax j (mem_of_mem_erase hj))) hnext
  have hi' : mass u s = u i + mass u t := by rw [← he]; exact sum_insert hit
  have hr : mass u s ≤ Real.sqrt (u i) * total u s := by
    unfold total
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    exact (Real.mul_self_sqrt (hu j)).symm.trans_le
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hmax j hj)) (Real.sqrt_nonneg _))
  have hstep : Real.sqrt (u i)^3/(1000*total u s) ≤
      27/16*(total u s)^2-L^3*mass u s := by
    unfold b δ credit at hsmall
    have hc := congrArg (fun z : ℝ => L^3*z) (root_cube (hu i))
    linarith only [hw,hsmall,hc,congrArg (fun z => L^3*z) hi']
  refine (pow_le_pow_left₀ hm.le hr 3).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp hstep)
    (pow_nonneg hp.le 3)).trans_eq (by ring)

end CondensedAnalytic.OperatorIdeals.C1

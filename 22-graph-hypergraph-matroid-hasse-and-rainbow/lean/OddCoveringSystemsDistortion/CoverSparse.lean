import Mathlib
import OddCoveringSystemsDistortion.CoverSieve

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddCoveringSystemsDistortion

def oldPart (t : List Stage) (m : ℕ) : ℕ := Nat.gcd m (sizeQ t)

def blockPart (s : Stage) (m : ℕ) : ℕ := Nat.gcd m (s.1^s.2.1)

def pairPrice : List Stage → ℕ → ℕ → ℚ
  | [], _, _ => 1
  | s :: t, m, n =>
    let b := max (blockPart s m) (blockPart s n)
    (if b = 1 then 1 else 1/(1-s.2.2) * (1/(b : ℚ))) *
      pairPrice t (oldPart t m) (oldPart t n)

def activeClasses (L : List Class) (s : Stage) (t : List Stage) : Finset Class :=
  L.toFinset.filter fun c => c.2 ∣ sizeQ (s :: t) ∧ ¬ c.2 ∣ sizeQ t

def share (s : Stage) (m : ℕ) : ℚ := 1 / (blockPart s m : ℚ)

variable {s : Stage} {t : List Stage} {m n : ℕ}

theorem block_split (hv : Valid (s :: t)) (hm : m ∣ sizeQ (s :: t)) :
    oldPart t m * blockPart s m = m :=
  (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime (valid_cons.mp hv).2.2.2.2.1.symm).mpr hm

theorem pair_price (L : List Class) (hv : Valid t) (hm : m ∣ sizeQ t) (hn : n ∣ sizeQ t)
    (a b : ℕ) : expect L t (fun x => mark m a x * mark n b x) ≤ pairPrice t m n := by
  induction t generalizing m n with
  | nil =>
    rw [expect_nil, pairPrice]
    exact (mul_le_of_le_one_right (mark_bounds _ _ _).1
      (mark_bounds _ _ _).2).trans (mark_bounds _ _ _).2
  | cons s t ih =>
    have hp := (valid_cons.mp hv).1
    obtain ⟨i,hi,ei⟩ := (Nat.dvd_prime_pow hp).mp
      (show blockPart s m ∣ s.1^s.2.1 from Nat.gcd_dvd_right _ _)
    obtain ⟨j,hj,ej⟩ := (Nat.dvd_prime_pow hp).mp
      (show blockPart s n ∣ s.1^s.2.1 from Nat.gcd_dvd_right _ _)
    have hm' : oldPart t m ∣ sizeQ t := Nat.gcd_dvd_right _ _
    have hn' : oldPart t n ∣ sizeQ t := Nat.gcd_dvd_right _ _
    have eq : max (blockPart s m) (blockPart s n) = s.1^(max i j) := by
      rw [ei, ej]
      rcases le_total i j with h | h
      · rw [max_eq_right h, max_eq_right (Nat.pow_le_pow_right hp.pos h)]
      · rw [max_eq_left h, max_eq_left (Nat.pow_le_pow_right hp.pos h)]
    have hc : (if s.1 ^ max i j = 1 then (1:ℚ) else
        1 / (1-s.2.2) * (1 / ((s.1 ^ max i j : ℕ) : ℚ))) = capR s (max i j) := by
      unfold capR
      by_cases he : max i j = 0
      · simp [he]
      have ho : 1 < s.1 ^ max i j := Nat.one_lt_pow he hp.one_lt
      rw [ite_eq_right ho.ne', ite_eq_right he, Nat.cast_pow]
    rw [pairPrice, eq, hc, expect_cons L hv]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (valid_tail hv) hm' hn')
      (capR_nonneg hv _))
    rw [← expect_mul]
    apply expect_mono L (valid_tail hv)
    intro x
    have h := pair_step L hv hi hj hm' hn' a b x
    rwa [← ei, ← ej, block_split hv hm, block_split hv hn] at h

theorem class_price (L : List Class) (hv : Valid t) (hm : m ∣ sizeQ t)
    (a : ℕ) : expect L t (mark m a) ≤ pairPrice t m m := by
  have he (x : ℕ) : mark m a x * mark m a x = mark m a x := by
    unfold mark bitR
    split <;> norm_num
  simpa only [he] using pair_price L hv hm hm a a

theorem current_mean (hv : Valid (s :: t)) (a x : ℕ) :
    meanR (s.1 ^ s.2.1) (fun y => mark m a (x + sizeQ t*y)) ≤
      share s m * mark (oldPart t m) a x := by
  have h : blockPart s m ∣ s.1 ^ s.2.1 := Nat.gcd_dvd_right _ _
  have h' : oldPart t m ∣ sizeQ t := Nat.gcd_dvd_right _ _
  by_cases hx : Nat.ModEq (oldPart t m) x a
  · rw [mark_eq_one hx, mul_one]
    have h₁ := mean_mark (block_pos hv) h ((valid_cons.mp hv).2.2.2.2.1.of_dvd_left h) a x
    exact (mean_mono fun _ _ => mark_down (Nat.gcd_dvd_left _ _)).trans h₁
  · rw [mark_eq_zero hx, mul_zero]
    refine le_trans ?_ (mean_const (block_pos hv) 0).le
    apply mean_mono
    intro y _
    exact (mark_down (Nat.gcd_dvd_left m (sizeQ t))).trans_eq
      ((mark_lift h' a x y).trans (mark_eq_zero hx))

theorem active_alpha (L : List Class) (hv : Valid (s :: t)) (x : ℕ) :
    alpha L s t x ≤ ∑ c ∈ activeClasses L s t,
      share s c.2 * mark (oldPart t c.2) c.1 x := by
  have aux (n : ℕ) : bitR (newBad L s t n) ≤
      ∑ c ∈ activeClasses L s t, mark c.2 c.1 n := by
    by_cases h : newBad L s t n = true
    · rw [h, show bitR true = 1 by rfl]
      simp only [newBad, arrived, decide_eq_true_eq] at h
      obtain ⟨c,hc,hm,ho,he⟩ := h
      have hmem : c ∈ activeClasses L s t :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hc,hm,ho⟩
      apply le_trans _ (Finset.single_le_sum (fun _ _ => (mark_bounds _ _ _).1) hmem)
      exact (mark_eq_one (show Nat.ModEq c.2 n c.1 from he)).ge
    · simp only [bitR, h]
      exact Finset.sum_nonneg fun _ _ => (mark_bounds _ _ _).1
  apply (mean_mono fun y _ => aux (x + sizeQ t*y)).trans
  rw [mean_sum]
  exact Finset.sum_le_sum fun _ _ => current_mean hv _ _

def singleTotal (L : List Class) (s : Stage) (t : List Stage) : ℚ :=
  ∑ c ∈ activeClasses L s t,
    share s c.2 * pairPrice t (oldPart t c.2) (oldPart t c.2)

def pairTotal (L : List Class) (s : Stage) (t : List Stage) : ℚ :=
  ∑ c ∈ activeClasses L s t, ∑ d ∈ activeClasses L s t,
    share s c.2 * share s d.2 * pairPrice t (oldPart t c.2) (oldPart t d.2)

theorem sparse_first (L : List Class) (hv : Valid (s :: t)) :
    expect L t (alpha L s t) ≤ singleTotal L s t := by
  apply (expect_mono L (valid_tail hv) (active_alpha L hv)).trans
  rw [expect_sum, singleTotal]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [expect_mul]
  refine mul_le_mul_of_nonneg_left (class_price L (valid_tail hv) (Nat.gcd_dvd_right _ _) _) ?_
  unfold share
  positivity

theorem sparse_second (L : List Class) (hv : Valid (s :: t)) :
    expect L t (fun x => alpha L s t x ^ 2) ≤ pairTotal L s t := by
  apply (expect_mono L (valid_tail hv) (fun x =>
    pow_le_pow_left₀ (alpha_bounds L hv x).1 (active_alpha L hv x) 2)).trans
  simp only [sq, Finset.sum_mul_sum, expect_sum, pairTotal]
  refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => ?_
  simp_rw [mul_mul_mul_comm (share s c.2) _ (share s d.2), expect_mul]
  refine mul_le_mul_of_nonneg_left (pair_price L (valid_tail hv)
    (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _) _ _) ?_
  unfold share
  positivity

def sparseCost (L : List Class) (s : Stage) (t : List Stage) : ℚ :=
  min (singleTotal L s t) (1 / (4 * s.2.2 * (1 - s.2.2)) * pairTotal L s t)

theorem sparse_step (L : List Class) (hv : Valid (s :: t)) :
    stageMass L s t ≤ sparseCost L s t := by
  obtain ⟨_, _, hd, hd', _⟩ := valid_cons.mp hv
  have h : 0 < 1 - s.2.2 := by linarith
  exact le_min ((stage_first L hv).trans (sparse_first L hv))
    ((stage_second L hv).trans (mul_le_mul_of_nonneg_left (sparse_second L hv)
      (by positivity)))

theorem sparse_total (L : List Class) (hv : Valid t) :
    lossSum L t ≤ budget (sparseCost L) t := by
  induction t with
  | nil => exact le_rfl
  | cons s t ih =>
    rw [lossSum, budget]
    exact add_le_add (ih (valid_tail hv)) (sparse_step L hv)

/-- Missing moduli stay absent. Repeated moduli, even with different residues, are allowed. -/
theorem sparse_certificate {L : List Class} (hp : Proper L) (hv : Valid t)
    (hq : ∀ c ∈ L, c.2 ∣ sizeQ t) (small : budget (sparseCost L) t < 1) :
    (uncovered L (sizeQ t)).Nonempty :=
  nonempty_by_distortion hp hv hq ((sparse_total L hv).trans_lt small)

end OddCoveringSystemsDistortion

#print axioms OddCoveringSystemsDistortion.block_split
#print axioms OddCoveringSystemsDistortion.pair_price
#print axioms OddCoveringSystemsDistortion.class_price
#print axioms OddCoveringSystemsDistortion.current_mean
#print axioms OddCoveringSystemsDistortion.active_alpha
#print axioms OddCoveringSystemsDistortion.sparse_first
#print axioms OddCoveringSystemsDistortion.sparse_second
#print axioms OddCoveringSystemsDistortion.sparse_step
#print axioms OddCoveringSystemsDistortion.sparse_total
#print axioms OddCoveringSystemsDistortion.sparse_certificate

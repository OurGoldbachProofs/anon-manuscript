import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section

theorem hardy_restriction_bound {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (t : ℝ) :
    (Real.exp (2*b*t) + Real.exp (2*c*t)) / (Real.exp (2*a*t) + Real.exp (2*c*t)) ≤ 2 := by
  apply (div_le_iff₀ (by positivity)).mpr
  rcases le_total t 0 with h | h
  · have h₁ := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right
      (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℝ) ≤ 2)) h)
    linarith [Real.exp_pos (2*a*t), Real.exp_pos (2*c*t)]
  · have h₁ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hbc (by norm_num : (0:ℝ) ≤ 2)) h)
    linarith [Real.exp_pos (2*a*t)]

/-- The residue kernel on units. The raw family difference is twice the projector difference. -/
def oddProjector (q : ℕ) (n m : ℤ) : ℝ :=
  (if (n-m) % (q:ℤ) = 0 then 1 else 0) - (if (n+m) % (q:ℤ) = 0 then 1 else 0)

theorem halves_indicator {N : ℤ} (hN : 0 < N) (t : ℤ) :
    (if t % N = 0 then (1:ℝ) else 0) =
      (if t % (2*N) = 0 then 1 else 0) + (if t % (2*N) = N then 1 else 0) := by
  have h : t % N = 0 ↔ t % (2*N) = 0 ∨ t % (2*N) = N := by
    rw [← Int.dvd_iff_emod_eq_zero]
    constructor
    · rintro ⟨k,rfl⟩
      rcases Int.even_or_odd k with ⟨l,rfl⟩ | ⟨l,rfl⟩
      · left
        rw [show N*(l+l) = l*(2*N) by ring, Int.mul_emod_left]
      · right
        rw [show N*(2*l+1) = N+l*(2*N) by ring, Int.add_mul_emod_self_right,
          Int.emod_eq_of_lt hN.le (by omega)]
    · intro he
      have ht := Int.emod_add_mul_ediv t (2*N)
      rcases he with he | he
      · refine ⟨2*(t/(2*N)), ?_⟩
        rw [he,zero_add, mul_assoc] at ht
        rw [mul_left_comm 2 N] at ht; exact ht.symm
      · refine ⟨1+2*(t/(2*N)), ?_⟩
        rw [he] at ht
        linear_combination -ht
  simp only [h]
  split_ifs <;> norm_num
  all_goals omega

theorem odd_projector_difference {N : ℕ} (hN : 4 ≤ N) (n m : ℤ) :
    2 * (oddProjector (2*N) n m - oddProjector N n m) =
      2 * ((if (n+m) % (2*(N:ℤ)) = N then (1:ℝ) else 0) -
           (if (n-m) % (2*(N:ℤ)) = N then (1:ℝ) else 0)) := by
  unfold oddProjector
  push_cast
  rw [halves_indicator (N := N) (by omega) (n-m), halves_indicator (N := N) (by omega) (n+m)]
  ring

theorem projector_diagonal {N n : ℕ} (hN : 4 ≤ N) (hn : Nat.Coprime N n) :
    oddProjector N n n = oddProjector (2*N) n n := by
  have h : ¬ N ∣ n+n := by
    rw [← two_mul]
    intro hx
    have := Nat.le_of_dvd (by decide : 0 < 2) (hn.dvd_of_dvd_mul_right hx)
    omega
  have h' : ¬ 2*N ∣ n+n := fun hx => h ((dvd_mul_left _ _).trans hx)
  simp only [oddProjector, sub_self, Int.zero_emod, ↓reduceIte, ← Int.dvd_iff_emod_eq_zero]
  norm_cast
  simp [h,h']

theorem central_odd_reflection {N : ℕ} (hN : 4 ≤ N) {n m : ℤ}
    (h₁ : (N:ℤ) < 3*n) (h₂ : 3*n < 2*N) (h₃ : (N:ℤ) < 3*m) (h₄ : 3*m < 2*N) :
    oddProjector N n m - oddProjector (2*N) n m = -(if n+m = N then 1 else 0) := by
  have h := odd_projector_difference hN n m
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ n+m) (by omega : n+m < 2*(N:ℤ))] at h
  have hn : (n-m) % (2*(N:ℤ)) ≠ N := by
    rcases le_or_gt m n with hm | hm
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    · rw [← Int.add_mul_emod_self_right (n-m) (1:ℤ), Int.emod_eq_of_lt (by omega) (by omega)]
      omega
  simp only [hn, ↓reduceIte] at h
  linarith

theorem two_shift_square {N : ℕ} (h : Even N) :
    (1 + (N : ZMod (2*N)))^2 = 1 := by
  have hz := (ZMod.natCast_eq_zero_iff (N*(N+2)) (2*N)).mpr (by
    rw [mul_comm 2 N]
    exact Nat.mul_dvd_mul_left N (even_iff_two_dvd.mp (h.add (by decide : Even 2))))
  push_cast at hz
  linear_combination hz

theorem two_shift_distinct {N : ℕ} (h : 4 ≤ N) :
    1 + (N : ZMod (2*N)) ≠ 1 ∧ 1 + (N : ZMod (2*N)) ≠ -1 := by
  constructor
  · intro he
    have hz : (N : ZMod (2*N)) = 0 := by linear_combination he
    have := Nat.le_of_dvd (by omega : 0 < N) ((ZMod.natCast_eq_zero_iff ..).mp hz)
    omega
  · intro he
    have hz : ((N+2 : ℕ) : ZMod (2*N)) = 0 := by push_cast; linear_combination he
    have := Nat.le_of_dvd (by omega : 0 < N+2) ((ZMod.natCast_eq_zero_iff ..).mp hz)
    omega

theorem two_shift_odd (N : ℕ) {m : ℕ} (hm : Odd m) :
    (1 + (N : ZMod (2*N))) * m = m + N := by
  obtain ⟨k,rfl⟩ := hm
  have hz := (ZMod.natCast_eq_zero_iff (2*N) (2*N)).mpr (dvd_refl _)
  push_cast at *
  linear_combination (k : ZMod (2*N)) * hz

def signWeight {d : ℕ} (N : ℕ) (s : ℂ) (χ : DirichletCharacter ℂ d) : ℂ :=
  (1 - χ (-1)) * (1 + s * χ (1 + (N : ZMod d))) / 4

def dvInd (d n : ℕ) : ℂ := if d ∣ n then 1 else 0

theorem descent_sum (N d : ℕ) [NeZero d] (s : ℂ) :
    ∑ χ : DirichletCharacter ℂ d, signWeight N s χ =
      d.totient / 4 * (1 - dvInd d 2 + s * (dvInd d N - dvInd d (N+2))) := by
  have h₁ : (-1 : ZMod d) = 1 ↔ d ∣ 2 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    constructor <;> intro h <;> linear_combination -h
  have h₂ : 1 + (N : ZMod d) = 1 ↔ d ∣ N := by simp [ZMod.natCast_eq_zero_iff]
  have h₃ : (-1 : ZMod d) * (1 + N) = 1 ↔ d ∣ (N+2) := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    constructor <;> intro h <;> linear_combination -h
  calc
    _ = ∑ χ : DirichletCharacter ℂ d, (χ 1 - χ (-1) +
          s * (χ (1 + N) - χ (-1 * (1 + N)))) / 4 := by
      apply Finset.sum_congr rfl
      intro χ _
      rw [signWeight, map_mul, map_one]
      ring
    _ = _ := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      simp only [DirichletCharacter.sum_characters_eq, h₁, h₂, h₃, dvInd, ↓reduceIte]
      split_ifs <;> ring

open DirichletCharacter ArithmeticFunction

theorem family_descent {N d : ℕ} [NeZero (2*N)] (hN : Even N) (hd : d ∣ 2*N) (s : ℂ) :
    (∑ χ : DirichletCharacter ℂ (2*N) with χ.conductor ∣ d, signWeight N s χ) =
      d.totient / 4 * (1 - dvInd d 2 + s * (dvInd d N - dvInd d (N+2))) := by
  have : NeZero d := ⟨by rintro rfl; simp [NeZero.ne (2*N)] at hd⟩
  rw [← descent_sum]
  symm
  refine Finset.sum_bij (fun χ _ => changeLevel hd χ) ?_ ?_ ?_ ?_
  · intro χ _
    simp [conductor_changeLevel, conductor_dvd_level]
  · exact fun _ _ _ _ h => changeLevel_injective hd h
  · intro χ h
    obtain ⟨_,ψ,hψ⟩ := (χ.mem_conductorSet_iff_conductor_dvd hd).mpr (Finset.mem_filter.mp h).2
    exact ⟨ψ, Finset.mem_univ _, hψ.symm⟩
  · intro χ _
    have hu : IsUnit (1 + (N : ZMod (2*N))) :=
      ⟨⟨_, 1 + N, by rw [← sq, two_shift_square hN], by rw [← sq, two_shift_square hN]⟩, rfl⟩
    have hu' := χ.changeLevel_eq_cast_of_dvd hd hu.unit
    have hm := χ.changeLevel_eq_cast_of_dvd hd (-1)
    simp only [IsUnit.unit_spec, ZMod.cast_add hd, ZMod.cast_natCast hd, ZMod.cast_one hd] at hu'
    simp only [Units.val_neg, Units.val_one, ZMod.cast_neg hd, ZMod.cast_one hd] at hm
    rw [signWeight, signWeight, hm, hu']

/-- Count each missing prime layer once, indexed by the intermediate level. -/
theorem log_defect {M c : ℕ} (hM : M ≠ 0) (hc : c ∣ M) :
    Real.log M - Real.log c =
      ∑ d ∈ M.divisors with c ∣ d, vonMangoldt (M/d) := by
  have hcp := Nat.pos_of_dvd_of_pos hc (Nat.pos_of_ne_zero hM)
  have hp := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hc) hcp
  rw [← Real.log_div (by positivity) (by positivity), ← Nat.cast_div hc (by positivity),
    ← vonMangoldt_sum]
  refine Finset.sum_bij (fun i _ => M/i) ?_ ?_ ?_ ?_
  · intro i hi
    have h := (Nat.dvd_div_iff_mul_dvd hc).mp (Nat.dvd_of_mem_divisors hi)
    have hiM : i ∣ M := dvd_trans (dvd_mul_left i c) h
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hiM, hM⟩,
      (Nat.dvd_div_iff_mul_dvd hiM).mpr (mul_comm c i ▸ h)⟩
  · intro i hi j hj he
    have h := congrArg (M / ·) he
    rwa [Nat.div_div_self ((Nat.dvd_of_mem_divisors hi).trans (Nat.div_dvd_of_dvd hc)) hM,
         Nat.div_div_self ((Nat.dvd_of_mem_divisors hj).trans (Nat.div_dvd_of_dvd hc)) hM] at h
  · intro d hd
    obtain ⟨hd,hcd⟩ := Finset.mem_filter.mp hd
    have he := Nat.dvd_of_mem_divisors hd
    refine ⟨M/d, Nat.mem_divisors.mpr ⟨?_,hp.ne'⟩, Nat.div_div_self he hM⟩
    apply (Nat.dvd_div_iff_mul_dvd hc).mpr
    exact (mul_dvd_mul_right hcd (M/d)).trans (by rw [Nat.mul_div_cancel' he])
  · intro i hi
    rw [Nat.div_div_self ((Nat.dvd_of_mem_divisors hi).trans (Nat.div_dvd_of_dvd hc)) hM]

theorem mangoldt_double (n : ℕ) :
    vonMangoldt (2*n) = if n = 1 then Real.log 2 else
      if 2 ∣ n then vonMangoldt n else 0 := by
  by_cases h : n = 1
  · simp [h, vonMangoldt_apply_prime Nat.prime_two]
  have aux : ∀ k : ℕ, 2 ∣ k → vonMangoldt k ≠ 0 → ∃ i : ℕ, k = 2^(i+1) := by
    intro k hk hz
    obtain ⟨p,j,hp,hj,rfl⟩ := vonMangoldt_ne_zero_iff.mp hz
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (Nat.prime_iff.mpr hp)).mp
      (Nat.prime_two.dvd_of_dvd_pow hk)
    subst p
    exact ⟨j-1, by rw [Nat.sub_add_cancel hj]⟩
  simp only [h, ↓reduceIte]
  by_cases hz : vonMangoldt (2*n) = 0
  · rw [hz]
    split_ifs with he
    · by_contra hne
      obtain ⟨i,rfl⟩ := aux n he (Ne.symm hne)
      rw [← pow_succ', vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime Nat.prime_two] at hz
      exact (Real.log_pos (by norm_num : (1:ℝ) < (2:ℕ))).ne' hz
    · rfl
  obtain ⟨i,hi⟩ := aux _ (dvd_mul_right _ _) hz
  rw [pow_succ'] at hi
  have hh := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hi
  subst n
  have hi0 : i ≠ 0 := by rintro rfl; simp at h
  rw [← pow_succ', vonMangoldt_apply_pow (by omega), vonMangoldt_apply_pow hi0,
    ite_eq_left (dvd_pow_self 2 hi0)]

/-- The even quotient in this divisor sum only contributes powers of two. -/
def liftSum (N : ℕ) : ℝ :=
  ∑ d ∈ N.divisors, (d.totient : ℝ) * vonMangoldt (2*(N/d))

theorem liftSum_eq {N : ℕ} (hN : N ≠ 0) :
    liftSum N = (N.totient : ℝ)*Real.log 2*(if 2 ∣ N then 2 else 1) := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    have divStep (d : ℕ) (hd : d ∈ N.divisors) (hne : d ≠ N) :
        (d.totient : ℝ) * vonMangoldt (2*(N/d)) =
        if d*2 ∣ N then (d.totient : ℝ)*vonMangoldt (N/d) else 0 := by
      have he := Nat.dvd_of_mem_divisors hd
      have hh : N/d ≠ 1 := fun h => hne (by simpa [h] using Nat.mul_div_cancel' he)
      simp [mangoldt_double, hh, Nat.dvd_div_iff_mul_dvd he, mul_ite]
    have hs : liftSum N = (N.totient : ℝ)*Real.log 2 +
        ∑ d ∈ N.divisors with d*2 ∣ N, (d.totient : ℝ)*vonMangoldt (N/d) := by
      unfold liftSum
      rw [Finset.sum_filter, ← Finset.add_sum_erase _ _ (Nat.mem_divisors_self N hN),
        ← Finset.add_sum_erase _ (fun d => if d*2 ∣ N then _ else _) (Nat.mem_divisors_self N hN)]
      have hp : ¬N*2 ∣ N := fun h => by
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hN) h
        omega
      simp only [Nat.div_self (Nat.pos_of_ne_zero hN), mul_one, hp, ↓reduceIte, zero_add,
        vonMangoldt_apply_prime Nat.prime_two]
      exact congrArg _ (Finset.sum_congr rfl fun d hd =>
        divStep d (Finset.mem_erase.mp hd).2 (Finset.mem_erase.mp hd).1)
    rw [hs]
    split_ifs with h
    · obtain ⟨n,rfl⟩ := h
      have hn : n ≠ 0 := by omega
      have he : ((2*n).divisors.filter fun d => d*2 ∣ 2*n) = n.divisors := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, hN, hn, ne_eq, not_false_eq_true, and_true]
        rw [mul_comm d, mul_dvd_mul_iff_left (by decide : (2:ℕ) ≠ 0)]
        exact and_iff_right_of_imp fun h => h.trans (dvd_mul_left _ _)
      rw [he]
      have hi := ih n (by omega) hn
      have hw : (∑ d ∈ n.divisors, (d.totient : ℝ)*vonMangoldt (2*n/d)) = liftSum n :=
        Finset.sum_congr rfl fun d hd => by rw [Nat.mul_div_assoc 2 (Nat.dvd_of_mem_divisors hd)]
      rw [hw, hi]
      split_ifs with hn₂
      · rw [Nat.totient_two_mul_of_even (even_iff_two_dvd.mpr hn₂)]
        push_cast
        ring
      · rw [Nat.totient_two_mul_of_odd (Nat.odd_iff.mpr (by omega))]
        ring
    · rw [Finset.sum_eq_zero (fun d hd => False.elim
        (h ((dvd_mul_left 2 d).trans (Finset.mem_filter.mp hd).2)))]
      ring

def logContribution (M d : ℕ) : ℝ := d.totient * vonMangoldt (M/d)

theorem complementSum {N : ℕ} (hN : 4 ≤ N) (hn : Even N) :
    (∑ d ∈ (2*N).divisors with d ∣ N+2, logContribution (2*N) d) =
      2*vonMangoldt N + (if 4 ∣ N then 0 else 2*vonMangoldt (N/2)) := by
  have he : ((2*N).divisors.filter fun d => d ∣ N+2) =
      if 4 ∣ N then {1,2} else {1,2,4} := by
    ext d
    have hn₂ := even_iff_two_dvd.mp hn
    simp only [Finset.mem_filter, Nat.mem_divisors]
    have hd : d ∣ 2*N → d ∣ N+2 → d ≤ 4 := by
      intro h₁ h₂
      have h := Nat.dvd_sub (h₂.mul_left 2) h₁
      rw [show 2*(N+2)-2*N=4 by omega] at h
      exact Nat.le_of_dvd (by decide : 0 < 4) h
    split_ifs <;> simp only [Finset.mem_insert, Finset.mem_singleton]
    all_goals
      by_cases h : d ≤ 4
      · interval_cases d <;> omega
      · grind
  have hw : vonMangoldt (2*N) = vonMangoldt N := by
    rw [mangoldt_double, ite_eq_right (by omega : N ≠ 1), ite_eq_left (even_iff_two_dvd.mp hn)]
  rw [he]
  have h₄ : Nat.totient 4 = 2 := by decide
  split_ifs <;> norm_num [logContribution, hw, Nat.totient_two, h₄,
    show 2*N/4 = N/2 by omega] <;> ring

/-- Mean on the family with value s at 1+N. The new family takes s = −1. -/
def logMean (N : ℕ) (s : ℂ) : ℂ :=
  (∑ χ : DirichletCharacter ℂ (2*N), signWeight N s χ * Real.log χ.conductor) /
    ((N.totient : ℂ)/2)

theorem family_log_deficit {N : ℕ} (hN : 4 ≤ N) (hn : Even N) (s : ℂ) :
    (N.totient : ℂ)/2 * Real.log (2*N : ℕ) -
      (∑ χ : DirichletCharacter ℂ (2*N), signWeight N s χ * Real.log χ.conductor) =
      ∑ d ∈ (2*N).divisors, (d.totient : ℂ) / 4 *
        (1 - dvInd d 2 + s*(dvInd d N - dvInd d (N+2))) * vonMangoldt (2*N/d) := by
  have : NeZero (2*N) := ⟨by omega⟩
  have hs : (∑ χ : DirichletCharacter ℂ (2*N), signWeight N s χ) = N.totient / 2 := by
    have hh := family_descent hn (dvd_refl (2*N)) s
    simp only [conductor_dvd_level, Finset.filter_true, Nat.totient_two_mul_of_even hn, dvInd,
      ite_eq_right (show ¬2*N ∣ 2 by intro h; have := Nat.le_of_dvd (by decide) h; omega),
      ite_eq_right (show ¬2*N ∣ N by intro h; have := Nat.le_of_dvd (by omega) h; omega),
      ite_eq_right (show ¬2*N ∣ N+2 by intro h; have := Nat.le_of_dvd (by omega) h; omega)] at hh
    rw [hh]
    push_cast
    ring
  rw [← hs, Finset.sum_mul, ← Finset.sum_sub_distrib]
  conv_lhs =>
    arg 2
    ext χ
    rw [← mul_sub, ← Complex.ofReal_sub, log_defect (by omega) χ.conductor_dvd_level,
      Finset.sum_filter, Complex.ofReal_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [← family_descent hn (Nat.dvd_of_mem_divisors hd) s, Finset.sum_filter, Finset.sum_mul]
  exact Finset.sum_congr rfl fun χ _ => by split_ifs <;> simp

theorem mean_log_conductor {N : ℕ} (hN : 4 ≤ N) (hn : Even N) :
    logMean N (-1) - logMean N 1 = 2*(Real.log 2 : ℂ) -
      (2*(vonMangoldt N : ℂ) + (if 4 ∣ N then 0 else 2*(vonMangoldt (N/2) : ℂ))) /
      N.totient := by
  have he : (∑ d ∈ (2*N).divisors with d ∣ N, logContribution (2*N) d) =
      (N.totient : ℝ) * Real.log 2 * 2 := by
    have hw : ((2*N).divisors.filter fun d => d ∣ N) = N.divisors := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2,by omega⟩, fun h => ⟨⟨h.1.trans (dvd_mul_left _ _),by omega⟩,h.1⟩⟩
    have hw' := liftSum_eq (N := N) (by omega)
    rw [ite_eq_left (even_iff_two_dvd.mp hn)] at hw'
    rw [hw, ← hw']
    exact Finset.sum_congr rfl fun d hd => by
      rw [logContribution, Nat.mul_div_assoc 2 (Nat.dvd_of_mem_divisors hd)]
  have hm := congrArg Complex.ofReal (congrArg₂ (· - ·) he (complementSum hN hn))
  rw [Finset.sum_filter, Finset.sum_filter, Complex.ofReal_sub, Complex.ofReal_sum,
    Complex.ofReal_sum, ← Finset.sum_sub_distrib] at hm
  have h := congrArg₂ (· - ·) (family_log_deficit hN hn 1) (family_log_deficit hN hn (-1))
  rw [← Finset.sum_sub_distrib] at h
  have hw : (N.totient : ℂ)/2 * Real.log (2*N : ℕ) -
      (∑ χ : DirichletCharacter ℂ (2*N), signWeight N 1 χ * Real.log χ.conductor) -
      ((N.totient : ℂ)/2 * Real.log (2*N : ℕ) -
      (∑ χ : DirichletCharacter ℂ (2*N), signWeight N (-1) χ * Real.log χ.conductor)) = (↑((N.totient : ℝ)*Real.log 2*2 -
      (2*vonMangoldt N + (if 4 ∣ N then 0 else 2*vonMangoldt (N/2)))) : ℂ) / 2 := by
    rw [← hm, Finset.sum_div]
    exact (Eq.trans h) (Finset.sum_congr rfl fun d _ => by
      unfold dvInd logContribution
      split_ifs <;> push_cast <;> ring)
  have hz : (N.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < N)).ne'
  unfold logMean
  rw [← sub_div, div_eq_iff (div_ne_zero hz (by norm_num))]
  rw [sub_mul, show ∀ x : ℂ, x / N.totient * (N.totient / 2 : ℂ) = x / 2 from
    fun x => by rw [← mul_div_assoc, div_mul_cancel₀ _ hz]]
  split_ifs at hw ⊢ <;> push_cast at hw ⊢ <;> linear_combination hw

/-- Write the exponent as a+2 to avoid negative natural powers. -/
theorem gap_two_power (a : ℕ) :
    logMean (2^(a+2)) (-1) - logMean (2^(a+2)) 1 =
      (2-1/(2:ℂ)^a)*(Real.log 2 : ℂ) := by
  have hd : 4 ∣ 2^(a+2) := by rw [pow_add]; exact dvd_mul_left 4 _
  have hp : 4 ≤ 2^(a+2) := Nat.le_of_dvd (by positivity) hd
  rw [mean_log_conductor hp (even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans hd)),
    ite_eq_left hd, vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime Nat.prime_two,
    Nat.totient_prime_pow_succ Nat.prime_two (a+1)]
  norm_num [pow_succ]
  ring

theorem gap_twice_prime_power {p e : ℕ} (hp : p.Prime) (ho : 2 < p) (he : 0 < e) :
    logMean (2*p^e) (-1) - logMean (2*p^e) 1 =
      2*(Real.log 2 : ℂ) - 2*(Real.log p : ℂ) / (p^e).totient := by
  have hn : 1 < p^e := one_lt_pow₀ (by omega) he.ne'
  have h : ¬2 ∣ p^e := fun h =>
    (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow h) |>.not_lt ho
  rw [mean_log_conductor (by omega) (even_iff_two_dvd.mpr (dvd_mul_right _ _)),
    ite_eq_right (show ¬4 ∣ 2*p^e by omega), mangoldt_double,
    ite_eq_right hn.ne', ite_eq_right h, Nat.mul_div_cancel_left _ (by decide),
    vonMangoldt_apply_pow he.ne', vonMangoldt_apply_prime hp,
    Nat.totient_two_mul_of_odd (Nat.odd_iff.mpr (by omega))]
  simp

theorem gap_otherwise {N : ℕ} (hN : 4 ≤ N) (hn : _root_.Even N)
    (h : ¬IsPrimePow N) (h' : 4 ∣ N ∨ ¬IsPrimePow (N/2)) :
    logMean N (-1) - logMean N 1 = 2*(Real.log 2 : ℂ) := by
  rw [mean_log_conductor hN hn, vonMangoldt_eq_zero_iff.mpr h]
  rcases h' with he | he
  · simp [he]
  · simp [vonMangoldt_eq_zero_iff.mpr he]

theorem gap_examples :
    logMean 8 (-1) - logMean 8 1 = 3*(Real.log 2 : ℂ)/2 ∧
    logMean 10 (-1) - logMean 10 1 = 2*(Real.log 2 : ℂ) - Real.log 5/2 ∧
    logMean 12 (-1) - logMean 12 1 = 2*(Real.log 2 : ℂ) ∧
    logMean 16 (-1) - logMean 16 1 = 7*(Real.log 2 : ℂ)/4 ∧
    logMean 18 (-1) - logMean 18 1 = 2*(Real.log 2 : ℂ) - Real.log 3/3 ∧
    logMean 30 (-1) - logMean 30 1 = 2*(Real.log 2 : ℂ) ∧
    logMean 60 (-1) - logMean 60 1 = 2*(Real.log 2 : ℂ) := by
  refine ⟨?_,?_,gap_otherwise (by decide) (by decide) (by decide) (by decide),?_,?_,
    gap_otherwise (by decide) (by decide) (by decide) (by decide +kernel),
    gap_otherwise (by decide) (by decide) (by decide) (by decide)⟩
  · convert gap_two_power 1 using 1
    ring
  · convert gap_twice_prime_power (p := 5) (e := 1) (by decide) (by decide) (by decide) using 1
    rw [show (5^1 : ℕ).totient = 4 by decide]
    push_cast
    ring
  · convert gap_two_power 2 using 1
    ring
  · convert gap_twice_prime_power (p := 3) (e := 2) (by decide) (by decide) (by decide) using 1
    rw [show (3^2 : ℕ).totient = 6 by decide]
    push_cast
    ring

open scoped Classical in
theorem descent_count {N d : ℕ} [NeZero (2*N)] (hN : _root_.Even N)
    (hd : d ∣ 2*N) {s : ℂ} (hs : s = 1 ∨ s = -1) :
    ((Finset.univ.filter fun χ : DirichletCharacter ℂ (2*N) =>
      χ.conductor ∣ d ∧ χ (-1) = -1 ∧ χ (1+N) = s).card : ℂ) =
      d.totient / 4 * (1 - dvInd d 2 + s * (dvInd d N - dvInd d (N+2))) := by
  rw [← family_descent hN hd s, ← Finset.sum_boole, Finset.sum_filter]
  refine Finset.sum_congr rfl fun χ _ => ?_
  have hu : χ (1+N) = 1 ∨ χ (1+N) = -1 := by
    apply sq_eq_one_iff.mp
    rw [← map_pow, two_shift_square hN, map_one]
  have ht : χ (-1) = 1 ∨ χ (-1) = -1 := χ.even_or_odd
  unfold signWeight
  rcases ht with ht | ht <;> rcases hu with hu | hu <;> rcases hs with rfl | rfl <;>
    by_cases hd' : χ.conductor ∣ d <;> norm_num [ht,hu,hd']

end

import Mathlib


private theorem primes_log_le {N : ℕ} (hN : 0 < N) (S : Finset ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ p ∣ N) :
    ∑ p ∈ S, Real.log (p : ℝ) ≤ Real.log (N : ℝ) := by
  have sub : S ⊆ N.primeFactors :=
    fun p hp => Nat.mem_primeFactors.mpr ⟨(hs p hp).1, (hs p hp).2, hN.ne'⟩
  have le : ∏ p ∈ S, p ≤ N := Nat.le_of_dvd hN
    ((Finset.prod_dvd_prod_of_subset _ _ (fun p => p) sub).trans (Nat.prod_primeFactors_dvd N))
  have pos (p : ℕ) (hp : p ∈ S) : 0 < (p : ℝ) := by exact_mod_cast (hs p hp).1.pos
  rw [← Real.log_prod (fun p hp => (pos p hp).ne')]
  exact Real.log_le_log (Finset.prod_pos pos) (by simpa only [Nat.cast_prod] using (Nat.cast_le.mpr le : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (N : ℝ)))

private theorem discr_bound :
    ∀ (N n : ℕ), 2 ≤ N → 1 ≤ n →
    ∀ (S : Finset ℕ) (e : ℕ → ℕ),
      (∀ p ∈ S, Nat.Prime p ∧ p ∣ N) →
      (∀ p ∈ S, 1 ≤ e p ∧ e p ∣ n) →
      S.sum (fun p => (1 - 1 / (e p : ℝ) + (padicValNat p (e p) : ℝ)) * Real.log (p : ℝ)) ≤
        Real.log (N : ℝ) + Real.log (n : ℝ) := by
  intro N n hN hn S e hs he
  have hN' : 0 < N := by omega
  have hn' : n ≠ 0 := by omega
  have sub : S ⊆ (Finset.range (N+n+1)).filter Nat.Prime := by
    intro p hp
    have h := Nat.le_of_dvd hN' (hs p hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (hs p hp).1⟩
  have dv := Finset.prod_dvd_prod_of_subset _ _ (fun p => p ^ multiplicity p n) sub
  rw [Nat.prod_pow_prime_multiplicity n hn' _ (by omega)] at dv
  have pos (p : ℕ) (hp : p ∈ S) : 0 < (p : ℝ) ^ multiplicity p n :=
    pow_pos (by exact_mod_cast (hs p hp).1.pos) _
  have bound : Real.log (∏ p ∈ S, (p : ℝ) ^ multiplicity p n) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (Finset.prod_pos pos) (by exact_mod_cast Nat.le_of_dvd hn dv)
  rw [Real.log_prod (fun p hp => (pos p hp).ne')] at bound
  refine le_trans ?_ (add_le_add (primes_log_le hN' S hs) bound)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  have ge : padicValNat p (e p) ≤ multiplicity p n := by
    rw [Nat.padicValNat_def, ← Nat.factorization_def _ (hs p hp).1,
      ← Nat.factorization_def _ (hs p hp).1]
    exact (Nat.factorization_le_iff_dvd (by have := (he p hp).1; omega) hn').mpr (he p hp).2 p
  have pl : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (hs p hp).1.one_le)
  rw [Real.log_pow]
  calc
    _ ≤ (1 + (multiplicity p n : ℝ)) * Real.log (p : ℝ) :=
      mul_le_mul_of_nonneg_right (add_le_add (sub_le_self _ (by positivity))
        (by exact_mod_cast ge)) pl
    _ = _ := by ring

open scoped Classical
open Finset

/-- Group prime powers by their least prime factor. The powers of a fixed
prime contribute at most log t, and every base is at most the square root. -/
private theorem high_powers (t : ℕ) (ht : 2 ≤ t) :
    (∑ m ∈ Finset.range (t + 1), if ∃ p k : ℕ, Nat.Prime p ∧ 2 ≤ k ∧ m = p ^ k
      then Real.log (m.minFac : ℝ) else 0) ≤ Real.sqrt (t : ℝ) * Real.log (t : ℝ) := by
  let S := (range (t+1)).filter (fun m => ∃ p k : ℕ, Nat.Prime p ∧ 2 ≤ k ∧ m = p ^ k)
  have spec (m : ℕ) (hm : m ∈ S) :
      m.minFac ∈ Icc 1 t.sqrt ∧ ∃ k ∈ Icc 1 (Nat.log m.minFac t), m.minFac ^ k = m := by
    obtain ⟨bound,p,k,hp,hk,rfl⟩ := mem_filter.mp hm
    have le : p^k ≤ t := Nat.le_of_lt_succ (mem_range.mp bound)
    rw [hp.pow_minFac (by omega : k ≠ 0)]
    refine ⟨mem_Icc.mpr ⟨hp.pos, Nat.le_sqrt.mpr ?_⟩,k,
      mem_Icc.mpr ⟨by omega,Nat.le_log_of_pow_le hp.one_lt le⟩,rfl⟩
    rw [← sq]
    exact (Nat.pow_le_pow_right hp.pos hk).trans le
  have base : ∀ m ∈ S, m.minFac ∈ Icc 1 t.sqrt := fun m hm => (spec m hm).1
  rw [← sum_filter]
  calc
    _ = ∑ p ∈ Icc 1 t.sqrt, ∑ m ∈ S with m.minFac = p, Real.log (p:ℝ) :=
      (sum_fiberwise_of_maps_to' (g := Nat.minFac) base (fun p => Real.log (p:ℝ))).symm
    _ ≤ ∑ _p ∈ Icc 1 t.sqrt, Real.log (t:ℝ) := by
      apply sum_le_sum
      intro p hp
      have pos := (mem_Icc.mp hp).1
      have sub : S.filter (fun m => m.minFac = p) ⊆ (Icc 1 (Nat.log p t)).image (fun k => p^k) := by
        intro m hm
        obtain ⟨h,e⟩ := mem_filter.mp hm
        rw [← e]
        exact mem_image.mpr (spec m h).2
      have card := (card_le_card sub).trans card_image_le
      rw [Nat.card_Icc,Nat.add_sub_cancel] at card
      rw [sum_const,nsmul_eq_mul]
      have lp : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast pos)
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) lp).trans ?_
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos (by exact_mod_cast pos : (0:ℝ) < p) _)
        (by exact_mod_cast Nat.pow_log_le_self p (by omega : t ≠ 0))
    _ ≤ _ := by
      rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast (show 1 ≤ t by omega)))
      rw [Real.le_sqrt (by positivity) (by positivity),sq]
      exact_mod_cast Nat.sqrt_le t
open scoped Classical

private theorem final_bound (est : (∀ (N X : ℕ), 2 ≤ N → 2 ≤ X →
  ∀ (C Cpow : ℕ → Prop),
    (∀ p : ℕ, Nat.Prime p → (Cpow p ↔ C p)) →
    ∀ (t : ℕ), t = X ∨ t = 2 * X →
      let ψC : ℝ := (Finset.range (t + 1)).sum (fun m =>
        if ∃ p k : ℕ, Nat.Prime p ∧ 1 ≤ k ∧ m = p ^ k ∧ Cpow m
        then Real.log (m.minFac : ℝ) else 0)
      let θNC : ℝ := (Finset.range (t + 1)).sum (fun q =>
        if Nat.Prime q ∧ ¬ q ∣ N ∧ C q then Real.log (q : ℝ) else 0)
      0 ≤ ψC - θNC ∧
      ψC - θNC ≤ Real.sqrt (t : ℝ) * Real.log (t : ℝ) + Real.log (N : ℝ) ∧
      ψC - θNC ≤ 2 * Real.sqrt (2 * (X : ℝ)) * Real.log (2 * (X : ℝ)) + Real.log (N : ℝ))) :
(∀ (N n X : ℕ), 2 ≤ N → 1 ≤ n → 2 ≤ X →
  let B : ℝ := Real.log (2 * (N : ℝ) * (X : ℝ))
  (1000 * (n : ℝ)) ^ 2 * B ^ 4 ≤ (X : ℝ) →
  n ≤ X ∧
  Real.log (N : ℝ) + Real.log (n : ℝ) ≤ B ∧
  Real.sqrt (2 * (X : ℝ)) *
    ((B / (2 * Real.pi) + 2) * ((n : ℝ) * B) + (B ^ 2 / (8 * Real.pi) + 2) * (n : ℝ)) +
    (n : ℝ) * (2 * Real.sqrt (2 * (X : ℝ)) * Real.log (2 * (X : ℝ)) + Real.log (N : ℝ)) ≤
    100 * (n : ℝ) * Real.sqrt (X : ℝ) * B ^ 2 ∧
  ∀ (δ : ℝ), 1 / (n : ℝ) ≤ δ →
    ∀ (C Cpow : ℕ → Prop),
      (∀ p : ℕ, Nat.Prime p → (Cpow p ↔ C p)) →
      ∀ (t : ℕ), t = X ∨ t = 2 * X →
        let ψC : ℝ := (Finset.range (t + 1)).sum (fun m =>
          if ∃ p k : ℕ, Nat.Prime p ∧ 1 ≤ k ∧ m = p ^ k ∧ Cpow m
          then Real.log (m.minFac : ℝ) else 0)
        let θNC : ℝ := (Finset.range (t + 1)).sum (fun q =>
          if Nat.Prime q ∧ ¬ q ∣ N ∧ C q then Real.log (q : ℝ) else 0)
        |ψC / δ - (t : ℝ)| ≤
          Real.sqrt (2 * (X : ℝ)) *
            ((B / (2 * Real.pi) + 2) * ((n : ℝ) * B) + (B ^ 2 / (8 * Real.pi) + 2) * (n : ℝ)) →
        |θNC / δ - (t : ℝ)| ≤ 100 * (n : ℝ) * Real.sqrt (X : ℝ) * B ^ 2) := by
  intro N n X hN hn hX B h
  have u : 2 ≤ (N : ℝ) := by exact_mod_cast hN
  have v : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have w : 2 ≤ (X : ℝ) := by exact_mod_cast hX
  have hp : 0 < (n : ℝ) := by linarith
  have hNp : 0 < (N : ℝ) := by linarith
  have hXp : 0 < (X : ℝ) := by linarith
  have b : 1 ≤ B := by
    apply (Real.le_log_iff_exp_le (by positivity : 0 < 2 * (N : ℝ) * X)).mpr
    nlinarith [Real.exp_one_lt_three, mul_le_mul u w (by norm_num) (by positivity)]
  have bp : 0 < B := by linarith
  have bs : B ≤ B ^ 2 := by nlinarith
  have small : (n : ℝ) ≤ X := by
    refine le_trans ?_ h
    have f : 1 ≤ B ^ 4 := one_le_pow₀ b
    nlinarith [mul_le_mul_of_nonneg_left f (sq_nonneg (1000 * (n : ℝ)))]
  refine ⟨by exact_mod_cast small, ?_, ?_⟩
  · rw [← Real.log_mul hNp.ne' hp.ne']
    apply Real.log_le_log (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left small hNp.le]
  have l : Real.log (2 * (X : ℝ)) ≤ B := by
    apply Real.log_le_log (by positivity)
    nlinarith
  have r : Real.log (N : ℝ) ≤ B := by
    apply Real.log_le_log hNp
    nlinarith
  have sq : 1 ≤ Real.sqrt (X : ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ X by linarith)
  have sq2 : Real.sqrt (2 * (X : ℝ)) ≤ 2 * Real.sqrt (X : ℝ) := by
    rw [Real.sqrt_mul (by norm_num)]
    gcongr
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have c1 : B / (2 * Real.pi) + 2 ≤ 3 * B := by
    have y : B / (2 * Real.pi) ≤ B :=
      (div_le_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_gt_three])
    linarith
  have c2 : B ^ 2 / (8 * Real.pi) + 2 ≤ 3 * B ^ 2 := by
    have y : B ^ 2 / (8 * Real.pi) ≤ B ^ 2 :=
      (div_le_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_gt_three])
    linarith
  let M := Real.sqrt (2 * (X : ℝ)) *
    ((B / (2 * Real.pi) + 2) * ((n : ℝ) * B) + (B ^ 2 / (8 * Real.pi) + 2) * (n : ℝ))
  let E := 2 * Real.sqrt (2 * (X : ℝ)) * Real.log (2 * (X : ℝ)) + Real.log (N : ℝ)
  have bound : M + n * E ≤ 100 * (n : ℝ) * Real.sqrt (X : ℝ) * B ^ 2 := by
    have logpos := Real.log_nonneg (show 1 ≤ 2 * (X : ℝ) by linarith)
    have r' : Real.log (N : ℝ) ≤ Real.sqrt (X : ℝ) * B ^ 2 :=
      (r.trans bs).trans (le_mul_of_one_le_left (sq_nonneg _) sq)
    unfold M E
    calc
      _ ≤ 2 * Real.sqrt (X : ℝ) * ((3 * B) * ((n : ℝ) * B) + (3 * B^2) * n) +
          n * (2 * (2 * Real.sqrt (X : ℝ)) * B^2 + Real.sqrt (X : ℝ) * B^2) := by
        have lt := l.trans bs
        gcongr
      _ = 17 * (n : ℝ) * Real.sqrt (X : ℝ) * B ^ 2 := by ring
      _ ≤ _ := by gcongr; norm_num
  refine ⟨bound, ?_⟩
  intro δ hδ C Cpow hC t ht ψ θ eq
  obtain ⟨he, _, hu⟩ := est N X hN hX C Cpow hC t ht
  change 0 ≤ ψ - θ at he
  change ψ - θ ≤ E at hu
  have hdp : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have mul : 1 ≤ (n : ℝ) * δ := by
    rw [mul_comm]
    exact (div_le_iff₀ hp).mp hδ
  calc
    _ = |(ψ / δ - (t : ℝ)) - (ψ - θ) / δ| := by congr 1; ring
    _ ≤ _ := abs_sub _ _
    _ ≤ M + n * E := by
      rw [abs_of_nonneg (div_nonneg he hdp.le)]
      refine add_le_add eq ((div_le_iff₀ hdp).mpr (hu.trans ?_))
      rw [mul_right_comm]
      exact le_mul_of_one_le_left (he.trans hu) mul
    _ ≤ _ := bound


private theorem single_bound (N : ℕ) (C Cpow : ℕ → Prop)
    (h : ∀ p : ℕ, Nat.Prime p → (Cpow p ↔ C p)) (m : ℕ) :
    let ψ := if ∃ p k : ℕ, Nat.Prime p ∧ 1 ≤ k ∧ m = p ^ k ∧ Cpow m
        then Real.log (m.minFac : ℝ) else 0
    let θ := if Nat.Prime m ∧ ¬ m ∣ N ∧ C m then Real.log (m : ℝ) else 0
    0 ≤ ψ - θ ∧ ψ - θ ≤
      (if ∃ p k : ℕ, Nat.Prime p ∧ 2 ≤ k ∧ m = p ^ k then Real.log (m.minFac:ℝ) else 0) +
      (if Nat.Prime m ∧ m ∣ N then Real.log (m:ℝ) else 0) := by
  dsimp only
  have nn : 0 ≤ Real.log (m.minFac:ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.minFac_pos m)
  have hh : 0 ≤ (if ∃ p k : ℕ, Nat.Prime p ∧ 2 ≤ k ∧ m = p ^ k then Real.log (m.minFac:ℝ)
      else 0) := by split <;> first | exact nn | exact le_rfl
  have bb : 0 ≤ (if Nat.Prime m ∧ m ∣ N then Real.log (m:ℝ) else 0) := by
    split
    · rename_i v
      rwa [v.1.minFac_eq] at nn
    exact le_rfl
  by_cases b : Nat.Prime m ∧ ¬ m ∣ N ∧ C m
  · have a : ∃ p k : ℕ, Nat.Prime p ∧ 1 ≤ k ∧ m = p ^ k ∧ Cpow m :=
      ⟨m,1,b.1,le_rfl,(pow_one m).symm,(h m b.1).mpr b.2.2⟩
    rw [ite_eq_left b,ite_eq_left a]
    rw [show Real.log (m.minFac:ℝ) = Real.log (m:ℝ) by rw [b.1.minFac_eq],sub_self]
    rw [b.1.minFac_eq] at hh
    exact ⟨le_rfl,add_nonneg hh bb⟩
  rw [ite_eq_right b,sub_zero]
  by_cases a : ∃ p k : ℕ, Nat.Prime p ∧ 1 ≤ k ∧ m = p ^ k ∧ Cpow m
  · rw [ite_eq_left a]
    refine ⟨nn,?_⟩
    obtain ⟨p,k,hp,hk,e,g⟩ := a
    by_cases k1 : k = 1
    · rw [k1,pow_one] at e
      have pm : Nat.Prime m := e ▸ hp
      have d : m ∣ N := by
        by_contra nd
        exact b ⟨pm,nd,(h m pm).mp g⟩
      rw [ite_eq_left (show Nat.Prime m ∧ m ∣ N from ⟨pm,d⟩)]
      exact (show Real.log (m.minFac:ℝ) ≤ Real.log (m:ℝ) by rw [pm.minFac_eq]).trans
        (le_add_of_nonneg_left hh)
    rw [ite_eq_left (show ∃ p k : ℕ, Nat.Prime p ∧ 2 ≤ k ∧ m = p ^ k from
      ⟨p,k,hp,by omega,e⟩)]
    exact le_add_of_nonneg_right bb
  rw [ite_eq_right a]
  exact ⟨le_rfl,add_nonneg hh bb⟩

private theorem psi_theta : (∀ (N X : ℕ), 2 ≤ N → 2 ≤ X →
  ∀ (C Cpow : ℕ → Prop),
    (∀ p : ℕ, Nat.Prime p → (Cpow p ↔ C p)) →
    ∀ (t : ℕ), t = X ∨ t = 2 * X →
      let ψC : ℝ := (Finset.range (t + 1)).sum (fun m =>
        if ∃ p k : ℕ, Nat.Prime p ∧ 1 ≤ k ∧ m = p ^ k ∧ Cpow m
        then Real.log (m.minFac : ℝ) else 0)
      let θNC : ℝ := (Finset.range (t + 1)).sum (fun q =>
        if Nat.Prime q ∧ ¬ q ∣ N ∧ C q then Real.log (q : ℝ) else 0)
      0 ≤ ψC - θNC ∧
      ψC - θNC ≤ Real.sqrt (t : ℝ) * Real.log (t : ℝ) + Real.log (N : ℝ) ∧
      ψC - θNC ≤ 2 * Real.sqrt (2 * (X : ℝ)) * Real.log (2 * (X : ℝ)) + Real.log (N : ℝ)) := by
  intro N X hn hx C Cp h t ht
  have t2 : 2 ≤ t := by omega
  have tx : (t:ℝ) ≤ 2 * X := by exact_mod_cast (show t ≤ 2 * X by omega)
  dsimp only
  rw [← Finset.sum_sub_distrib]
  refine ⟨Finset.sum_nonneg (fun m _ => (single_bound N C Cp h m).1), ?_⟩
  have le := Finset.sum_le_sum (s := Finset.range (t+1))
    (fun m _ => (single_bound N C Cp h m).2)
  rw [Finset.sum_add_distrib] at le
  have bad : (∑ m ∈ Finset.range (t+1), if Nat.Prime m ∧ m ∣ N then Real.log (m:ℝ) else 0)
      ≤ Real.log (N:ℝ) := by
    rw [← Finset.sum_filter]
    exact primes_log_le (by omega) _ (fun _ h => (Finset.mem_filter.mp h).2)
  have bound := le.trans (add_le_add (high_powers t t2) bad)
  refine ⟨bound,bound.trans (add_le_add_left ?_ _)⟩
  refine mul_le_mul ?_ (Real.log_le_log (by positivity) tx)
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ t by omega))) (by positivity)
  have hy := Real.sqrt_le_sqrt tx
  linarith [Real.sqrt_nonneg (2 * (X:ℝ))]

theorem Conjectures.Erdos.Ms24NonsplitGrenieMolteniShortWindowV2 : (letI := Classical.propDecidable;
(∀ (N n : ℕ), 2 ≤ N → 1 ≤ n →
  ∀ (S : Finset ℕ) (e : ℕ → ℕ),
    (∀ p ∈ S, Nat.Prime p ∧ p ∣ N) →
    (∀ p ∈ S, 1 ≤ e p ∧ e p ∣ n) →
    S.sum (fun p => (1 - 1 / (e p : ℝ) + (padicValNat p (e p) : ℝ)) * Real.log (p : ℝ)) ≤
      Real.log (N : ℝ) + Real.log (n : ℝ)) ∧
(∀ (N X : ℕ), 2 ≤ N → 2 ≤ X →
  ∀ (C Cpow : ℕ → Prop),
    (∀ p : ℕ, Nat.Prime p → (Cpow p ↔ C p)) →
    ∀ (t : ℕ), t = X ∨ t = 2 * X →
      let ψC : ℝ := (Finset.range (t + 1)).sum (fun m =>
        if ∃ p k : ℕ, Nat.Prime p ∧ 1 ≤ k ∧ m = p ^ k ∧ Cpow m
        then Real.log (m.minFac : ℝ) else 0)
      let θNC : ℝ := (Finset.range (t + 1)).sum (fun q =>
        if Nat.Prime q ∧ ¬ q ∣ N ∧ C q then Real.log (q : ℝ) else 0)
      0 ≤ ψC - θNC ∧
      ψC - θNC ≤ Real.sqrt (t : ℝ) * Real.log (t : ℝ) + Real.log (N : ℝ) ∧
      ψC - θNC ≤ 2 * Real.sqrt (2 * (X : ℝ)) * Real.log (2 * (X : ℝ)) + Real.log (N : ℝ)) ∧
(∀ (N n X : ℕ), 2 ≤ N → 1 ≤ n → 2 ≤ X →
  let B : ℝ := Real.log (2 * (N : ℝ) * (X : ℝ))
  (1000 * (n : ℝ)) ^ 2 * B ^ 4 ≤ (X : ℝ) →
  n ≤ X ∧
  Real.log (N : ℝ) + Real.log (n : ℝ) ≤ B ∧
  Real.sqrt (2 * (X : ℝ)) *
    ((B / (2 * Real.pi) + 2) * ((n : ℝ) * B) + (B ^ 2 / (8 * Real.pi) + 2) * (n : ℝ)) +
    (n : ℝ) * (2 * Real.sqrt (2 * (X : ℝ)) * Real.log (2 * (X : ℝ)) + Real.log (N : ℝ)) ≤
    100 * (n : ℝ) * Real.sqrt (X : ℝ) * B ^ 2 ∧
  ∀ (δ : ℝ), 1 / (n : ℝ) ≤ δ →
    ∀ (C Cpow : ℕ → Prop),
      (∀ p : ℕ, Nat.Prime p → (Cpow p ↔ C p)) →
      ∀ (t : ℕ), t = X ∨ t = 2 * X →
        let ψC : ℝ := (Finset.range (t + 1)).sum (fun m =>
          if ∃ p k : ℕ, Nat.Prime p ∧ 1 ≤ k ∧ m = p ^ k ∧ Cpow m
          then Real.log (m.minFac : ℝ) else 0)
        let θNC : ℝ := (Finset.range (t + 1)).sum (fun q =>
          if Nat.Prime q ∧ ¬ q ∣ N ∧ C q then Real.log (q : ℝ) else 0)
        |ψC / δ - (t : ℝ)| ≤
          Real.sqrt (2 * (X : ℝ)) *
            ((B / (2 * Real.pi) + 2) * ((n : ℝ) * B) + (B ^ 2 / (8 * Real.pi) + 2) * (n : ℝ)) →
        |θNC / δ - (t : ℝ)| ≤ 100 * (n : ℝ) * Real.sqrt (X : ℝ) * B ^ 2)) := by
  refine ⟨discr_bound,?_,?_⟩
  · intro N X a b C Cp c t d
    dsimp only
    have e := psi_theta N X a b C Cp c t d
    dsimp only at e
    convert! e using 1 <;> congr! 20
  · convert! final_bound psi_theta using 1
    congr! 38

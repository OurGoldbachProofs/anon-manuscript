import Mathlib
import EffectivePCFAndArborealGalois.ArborealInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectivePCFAndArborealGalois.OddPrimitive

export EffectivePCFAndArborealGalois.ArborealInterfaces (radical EffectiveABC abc_large threshold)

def criticalInt (c : ℤ) (n : ℕ) : ℤ := (fun x => x^2 + c)^[n] 0

def term (c : ℤ) (n : ℕ) : ℕ := (criticalInt c n).natAbs

theorem period_iff (c : ℤ) (b n : ℕ) :
    b ∣ term c n ↔ Function.IsPeriodicPt (fun x : ZMod b => x^2 + c) n 0 := by
  rw [term, ← Int.natCast_dvd_natCast, Int.dvd_natAbs, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h : (criticalInt c n : ZMod b) = (fun x : ZMod b => x^2 + c)^[n] 0 := by
    induction n with
    | zero => simp [criticalInt]
    | succ n ih =>
      unfold criticalInt at *
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      simp [ih]
  rw [h]
  rfl

theorem strong_gcd (c : ℤ) (j n : ℕ) :
    (term c j).gcd (term c n) = term c (j.gcd n) := by
  apply Nat.dvd_antisymm
  · rw [period_iff]
    exact ((period_iff _ _ _).mp (Nat.gcd_dvd_left _ _)).gcd
      ((period_iff _ _ _).mp (Nat.gcd_dvd_right _ _))
  · have h := (period_iff c (term c (j.gcd n)) _).mp (dvd_refl _)
    exact Nat.dvd_gcd ((period_iff _ _ _).mpr (h.trans_dvd (Nat.gcd_dvd_left _ _)))
      ((period_iff _ _ _).mpr (h.trans_dvd (Nat.gcd_dvd_right _ _)))

def earlier (c : ℤ) (n : ℕ) := 2 * ∏ j ∈ Finset.Icc 1 (n/2), term c j

theorem old_support {c : ℤ} {p j n : ℕ} (hj : 1 ≤ j) (hjn : j < n)
    (hpj : p ∣ term c j) (hpn : p ∣ term c n) : p ∣ earlier c n := by
  have ha := Nat.dvd_gcd hpj hpn
  rw [strong_gcd] at ha
  have he : j.gcd n ∈ Finset.Icc 1 (n/2) := by
    refine Finset.mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ hj, ?_⟩
    have hl := Nat.le_of_dvd hj (Nat.gcd_dvd_left j n)
    obtain ⟨k,hk⟩ := Nat.gcd_dvd_right j n
    have hk' : 2 ≤ k := by
      by_contra! h
      interval_cases k <;> simp at hk <;> omega
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    exact (Nat.mul_le_mul_left _ hk').trans hk.ge
  exact dvd_mul_of_dvd_right (dvd_trans ha (Finset.dvd_prod_of_mem _ he)) _

theorem rad_nonzero (A : ℕ) : radical A ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun _ h => (Nat.prime_of_mem_primeFactors h).ne_zero)

theorem rad_exp (A p : ℕ) :
    (radical A).factorization p = if p ∈ A.primeFactors then 1 else 0 := by
  unfold radical
  rw [Nat.factorization_prod (fun _ h => (Nat.prime_of_mem_primeFactors h).ne_zero),
    Finsupp.finsetSum_apply]
  have e (q : ℕ) (hq : q ∈ A.primeFactors) :
      q.factorization p = if q = p then 1 else 0 := by
    rw [(Nat.prime_of_mem_primeFactors hq).factorization, Finsupp.single_apply]
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq']

theorem no_new {A B : ℕ} (ha : A ≠ 0) (hb : B ≠ 0)
    (old : ∀ p, Nat.Prime p → A.factorization p = 1 → p ∣ B) : radical A ^ 2 ∣ A*B := by
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ (rad_nonzero A)) (mul_ne_zero ha hb)).mp
  intro p
  rw [Nat.factorization_mul ha hb, Nat.factorization_pow, Finsupp.smul_apply,
    smul_eq_mul, Finsupp.add_apply, rad_exp]
  split
  · rename_i hm
    obtain ⟨hp,hpa,_⟩ := Nat.mem_primeFactors.mp hm
    have hu : A.factorization p ≠ 0 := by
      rw [ne_eq, Nat.factorization_eq_zero_iff]; simp [hp, hpa, ha]
    by_cases ht : A.factorization p = 1
    · have hv : B.factorization p ≠ 0 := by
        rw [ne_eq, Nat.factorization_eq_zero_iff]; simp [hp, old p hp ht, hb]
      omega
    · omega
  · simp

/-- Bounds supplied by clearing a rational polynomial with critical values 0 and 1.
A is the absolute branch value and B includes 2 and all possible old primes. -/
structure Pullback (A B : ℕ) (t D b e : ℝ) where
  u : ℕ
  v : ℕ
  posU : 0 < u
  posV : 0 < v
  coprime : u.Coprime v
  above : threshold e < u+v
  size : D*t - b ≤ Real.log (u+v : ℕ)
  support : Real.log (radical (u*v*(u+v))) ≤ b + (D-7)*t + Real.log (radical A)
  value : Real.log A ≤ b + 8*t
  past : Real.log B ≤ t

theorem new_prime (abc : EffectiveABC) {A B : ℕ} {t D b e : ℝ}
    (ha : A ≠ 0) (hb : B ≠ 0) (hb0 : 0 ≤ b) (ht : 4*b < t)
    (he : 0 < e) (he' : e*D ≤ 1/2) (h : Pullback A B t D b e) :
    ∃ p : ℕ, p.Prime ∧ A.factorization p = 1 ∧ ¬p ∣ B := by
  by_contra! hn
  have hr := Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb))
    (no_new ha hb hn)
  have hpos (a : ℕ) : 0 < (radical a : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (rad_nonzero a)
  have hlog := Real.log_le_log (pow_pos (hpos A) 2)
    (show (radical A : ℝ)^2 ≤ (A:ℝ)*B by exact_mod_cast hr)
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity)] at hlog
  norm_num at hlog
  have hc := abc_large abc he h.posU h.posV h.coprime rfl h.above
  have hlog' := Real.log_le_log (show 0 < ((h.u+h.v : ℕ) : ℝ) by
    exact_mod_cast Nat.add_pos_left h.posU _) hc
  rw [Real.log_rpow (hpos _)] at hlog'
  have hrad : Real.log (radical (h.u*h.v*(h.u+h.v))) ≤ D*t - 2*t := by
    linarith [h.support, h.value, h.past]
  have ht' : 0 < t := by linarith
  nlinarith [h.size, mul_le_mul_of_nonneg_right he' ht'.le,
    mul_le_mul_of_nonneg_left hrad he.le]

def Primitive (c : ℤ) (n p : ℕ) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ (term c n).factorization p = 1 ∧
    ∀ j, 1 ≤ j → j < n → ¬p ∣ term c j

theorem fresh_branch (abc : EffectiveABC) {c : ℤ} {n A R : ℕ} {t D b e : ℝ}
    (fac : term c n = A*R) (ha : A ≠ 0) (hr : R ≠ 0)
    (disj : ∀ p, Nat.Prime p → p ∣ A → p ∣ R → p ∣ earlier c n)
    (hb : earlier c n ≠ 0) (hb0 : 0 ≤ b) (ht : 4*b < t)
    (he : 0 < e) (he' : e*D ≤ 1/2) (h : Pullback A (earlier c n) t D b e) :
    ∃ p, p ∣ A ∧ Primitive c n p := by
  obtain ⟨p,hp,he1,hn⟩ := new_prime abc ha hb hb0 ht he he' h
  have hpa : p ∣ A := by
    by_contra hx
    rw [Nat.factorization_eq_zero_of_not_dvd hx] at he1
    contradiction
  have hpr : ¬p ∣ R := fun hd => hn (disj _ hp hpa hd)
  refine ⟨p, hpa, hp, ?_, ?_, fun j hj hjn hpj => hn (old_support hj hjn hpj ?_)⟩
  · rintro rfl
    exact hn (dvd_mul_right _ _)
  · rw [fac, Nat.factorization_mul ha hr, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpr, he1, add_zero]
  · rw [fac]; exact dvd_mul_of_dvd_left hpa _

end EffectivePCFAndArborealGalois.OddPrimitive

#print axioms EffectivePCFAndArborealGalois.OddPrimitive.period_iff
#print axioms EffectivePCFAndArborealGalois.OddPrimitive.strong_gcd
#print axioms EffectivePCFAndArborealGalois.OddPrimitive.old_support
#print axioms EffectivePCFAndArborealGalois.OddPrimitive.rad_nonzero
#print axioms EffectivePCFAndArborealGalois.OddPrimitive.rad_exp
#print axioms EffectivePCFAndArborealGalois.OddPrimitive.no_new
#print axioms EffectivePCFAndArborealGalois.OddPrimitive.new_prime
#print axioms EffectivePCFAndArborealGalois.OddPrimitive.fresh_branch

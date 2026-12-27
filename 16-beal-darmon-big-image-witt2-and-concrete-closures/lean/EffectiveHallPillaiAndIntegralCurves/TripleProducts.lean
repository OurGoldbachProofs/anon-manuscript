import Mathlib
import EffectiveHallPillaiAndIntegralCurves.ProductEstimates

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveHallPillaiAndIntegralCurves.TripleProducts

local notation "ℒ" => RadicalDescent.L

/-- Every prime of P away from the shared support occurs to order at least l. -/
theorem outside {P F Q b y l : ℕ}
    (hP : 0 < P) (hF : 0 < F) (hb : 0 < b) (hy : 0 < y) (eq : P*F = b*y^l)
    (shared : ∀ p : ℕ, p.Prime → p ∣ P → p ∣ F → p ∣ Q)
    (coeff : ∀ p : ℕ, p.Prime → p ∣ b → p ∣ Q)
    {p : ℕ} (pr : p.Prime) (h : p ∣ P) (out : ¬p ∣ Q) :
    l ≤ P.factorization p := by
  have hf : ¬p ∣ F := fun e => out (shared p pr h e)
  have h₁ : ¬p ∣ b := fun e => out (coeff p pr e)
  have hd : p ∣ b*y^l := eq ▸ dvd_mul_of_dvd_left h F
  have h₂ := pr.dvd_of_dvd_pow ((pr.dvd_mul.mp hd).resolve_left h₁)
  have zw := congrArg (fun a : ℕ => a.factorization p) eq
  simp only [Nat.factorization_mul hP.ne' hF.ne', Nat.factorization_mul hb.ne'
    (pow_ne_zero l hy.ne'), Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply,
    smul_eq_mul, Nat.factorization_eq_zero_of_not_dvd hf, Nat.factorization_eq_zero_of_not_dvd h₁,
    add_zero, zero_add] at zw
  rw [zw]
  exact Nat.le_mul_of_pos_right _ (pr.factorization_pos_of_dvd hy.ne' h₂)

theorem radicalPower {P R Q l : ℕ} (hP : 0 < P) (hr : 0 < R) (hq : 0 < Q)
    (sq : Squarefree R)
    (hv : ∀ p : ℕ, p.Prime → p ∣ R → ¬p ∣ Q → l ≤ P.factorization p) :
    R^l ∣ Q^l*P := by
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  intro p
  simp only [Nat.factorization_mul (pow_ne_zero l hq.ne') hP.ne',
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  by_cases z : R.factorization p = 0
  · simp [z]
  have pr : p.Prime := of_not_not fun h => z (Nat.factorization_eq_zero_of_not_prime R h)
  have hd : p ∣ R := of_not_not fun h => z (Nat.factorization_eq_zero_of_not_dvd h)
  have r := (Nat.squarefree_iff_factorization_le_one hr.ne').mp sq p
  rw [show R.factorization p = 1 by omega, mul_one]
  by_cases hq' : p ∣ Q
  · exact (Nat.le_mul_of_pos_right l (pr.factorization_pos_of_dvd hq.ne' hq')).trans
      (Nat.le_add_right _ _)
  · exact (hv p pr hd hq').trans (Nat.le_add_left _ _)

def block (x d : ℕ) : ℕ := x*(x+d)*(x+2*d)

theorem overlap {x d k p : ℕ} (cop : x.Coprime d) (pr : p.Prime)
    (h : p ∣ block x d) {j : ℕ} (hj : 3 ≤ j) (hk : j < k)
    (hj' : p ∣ x+j*d) : p ∣ (k-1).factorial := by
  have f : ∀ i ≤ 2, p ∣ x+i*d → p ∣ (k-1).factorial := by
    intro i hi hd
    exact Nat.dvd_factorial pr.pos
      ((ProductEstimates.shared pr cop (by omega : i < j) hd hj').2.trans (by omega))
  unfold block at h
  rw [pr.dvd_mul, pr.dvd_mul] at h
  rcases h with (a | b) | c
  · exact f 0 (by decide) (by simpa using a)
  · exact f 1 (by decide) (by simpa using b)
  · exact f 2 le_rfl c

theorem tripleBound (abc : Interfaces.EffectiveABC) {x d R Q : ℕ}
    (hx : 0 < x) (hd : 0 < d) (cop : x.Coprime d)
    (hr : 0 < R) (hq : 0 < Q)
    (budget : R^2 ∣ Q^2*block x d)
    (primes : ∀ p : ℕ, p.Prime → p ∣ d*block x d → p ∣ R) :
    x+d ≤ max (Interfaces.threshold (1/6)) (Q^5*2^7) := by
  have hx' : 0 < x+d := by omega
  have hb : 0 < block x d := by unfold block; positivity
  have hc := (cop.symm.mul_right ((Nat.coprime_add_mul_right_right d x 2).mpr cop.symm)).pow_left 2
  have r := abc.estimate (1/6) (by norm_num) (d^2) (x*(x+2*d)) ((x+d)^2)
    (by positivity) (by positivity) (by positivity) hc (ProductEstimates.threeTerms x d)
  rcases le_max_iff.mp r with lt | gt
  · exact le_max_of_le_left ((Nat.le_pow (by decide : 0 < 2)).trans (by exact_mod_cast lt))
  apply le_max_of_le_right
  have dv : Interfaces.rad (d^2*(x*(x+2*d))*(x+d)^2) ∣ R := by
    apply RadicalDescent.detect hr
    intro p pr hp
    apply primes p pr
    unfold block
    simp only [pr.dvd_mul] at hp ⊢
    rcases hp with a | (b | c) | w
    · exact Or.inl (pr.dvd_of_dvd_pow a)
    · exact Or.inr (Or.inl (Or.inl b))
    · exact Or.inr (Or.inr c)
    · exact Or.inr (Or.inl (Or.inr (pr.dvd_of_dvd_pow w)))
  have cc := gt.trans (Real.rpow_le_rpow (by positivity)
    (Nat.cast_le.mpr (Nat.le_of_dvd hr dv)) (by norm_num))
  have hl := Real.log_le_log (by positivity) cc
  rw [Real.log_rpow (by positivity)] at hl
  change ℒ ((x+d)^2) ≤ (1+1/6)*ℒ R at hl
  rw [RadicalDescent.power] at hl
  have cost := RadicalDescent.mono (by positivity) (Nat.le_of_dvd (by positivity) budget)
  have size : block x d ≤ (2*(x+d))^3 := by
    unfold block
    rw [pow_succ, sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have hu := RadicalDescent.mono hb size
  rw [RadicalDescent.product (by positivity) hb, RadicalDescent.power, RadicalDescent.power] at cost
  rw [RadicalDescent.power, RadicalDescent.product (by decide) hx'] at hu
  apply PillaiBounds.fromLog hx' (by positivity)
  rw [RadicalDescent.product (by positivity) (by positivity), RadicalDescent.power,
    RadicalDescent.power]
  push_cast at hl hu cost ⊢
  linarith [RadicalDescent.nonneg Q]

theorem hit {p : ℕ} (pr : p.Prime) (f : ℕ → ℕ) (m : ℕ)
    (h : p ∣ ∏ i ∈ Finset.range m, f i) : ∃ i < m, p ∣ f i := by
  induction m with
  | zero => simp [pr.not_dvd_one] at h
  | succ m ih =>
    rw [Finset.prod_range_succ, pr.dvd_mul] at h
    rcases h with h₁ | h₂
    · obtain ⟨i,hi,u⟩ := ih h₁
      exact ⟨i, by omega, u⟩
    · exact ⟨m, Nat.lt_succ_self _, h₂⟩

theorem toRad {p z : ℕ} (pr : p.Prime) (hz : 0 < z) (h : p ∣ z) :
    p ∣ Interfaces.rad z :=
  pr.dvd_of_dvd_pow (h.trans (Nat.dvd_prod_primeFactors_pow_self hz.ne'))

theorem fixedProgression (abc : Interfaces.EffectiveABC) {x d b y k l : ℕ}
    (hx : 0 < x) (hd : 0 < d) (hb : 0 < b) (hy : 0 < y)
    (hk : 3 ≤ k) (hl : 2 ≤ l) (cop : x.Coprime d)
    (eq : (∏ i ∈ Finset.range k, (x+i*d)) = b*y^l) :
    x+d ≤ max (Interfaces.threshold (1/6)) ((Interfaces.rad (d*b*(k-1).factorial))^5*2^7) := by
  let F := ∏ i ∈ Finset.range (k-3), (x+(3+i)*d)
  have hf : 0 < F := Finset.prod_pos fun _ _ => by positivity
  have h₀ : 0 < block x d := by unfold block; positivity
  have cut : block x d * F = b*y^l := by
    rw [← eq, show k = 3+(k-3) by omega, Finset.prod_range_add]
    simp [F, block, Finset.prod_range_succ]
  let q := d*b*(k-1).factorial
  have hq : 0 < q := Nat.mul_pos (Nat.mul_pos hd hb) (Nat.factorial_pos _)
  have hs : ∀ p : ℕ, p.Prime → p ∣ block x d → p ∣ F → p ∣ Interfaces.rad q := by
    intro p pr hp ht
    obtain ⟨i,hi,hu⟩ := hit pr (fun i => x+(3+i)*d) (k-3) ht
    exact toRad pr hq (dvd_mul_of_dvd_right
      (overlap cop pr hp (by omega : 3 ≤ 3+i) (by omega : 3+i < k) hu) _)
  have hc : ∀ p : ℕ, p.Prime → p ∣ b → p ∣ Interfaces.rad q :=
    fun p pr h => toRad pr hq (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
  have hR := Interfaces.radPos (d*block x d)
  apply tripleBound abc hx hd cop hR (Interfaces.radPos q) _
    (fun _ pr h => toRad pr (by positivity) h)
  apply radicalPower h₀ hR (Interfaces.radPos q) (Nat.squarefree_prod_primeFactors _)
  intro p pr hp hnot
  have hv := hp.trans (Nat.prod_primeFactors_dvd (d*block x d))
  have hd' : ¬p ∣ d := fun z => hnot (toRad pr hq
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left z _) _))
  exact hl.trans (outside h₀ hf hb hy cut hs hc pr ((pr.dvd_mul.mp hv).resolve_left hd') hnot)

end EffectiveHallPillaiAndIntegralCurves.TripleProducts

#print axioms EffectiveHallPillaiAndIntegralCurves.TripleProducts.outside
#print axioms EffectiveHallPillaiAndIntegralCurves.TripleProducts.radicalPower
#print axioms EffectiveHallPillaiAndIntegralCurves.TripleProducts.overlap
#print axioms EffectiveHallPillaiAndIntegralCurves.TripleProducts.tripleBound
#print axioms EffectiveHallPillaiAndIntegralCurves.TripleProducts.hit
#print axioms EffectiveHallPillaiAndIntegralCurves.TripleProducts.toRad
#print axioms EffectiveHallPillaiAndIntegralCurves.TripleProducts.fixedProgression

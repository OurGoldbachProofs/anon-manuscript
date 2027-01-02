module
public import SparseProgressionsJ4.Defs
@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace SparseProgressionsJ4
noncomputable section

def good {q : ℕ} (h : ℕ) (x : ZMod q) : ℝ := by
  classical
  exact if IsUnit x ∧ IsUnit (x + h) then 1 else 0

theorem castHit (q h x : ℕ) : good h (x : ZMod q) = hit q h x := by
  simp [good, hit, ← Nat.cast_add, ZMod.isUnit_iff_coprime]

theorem countSum (q h : ℕ) [NeZero q] : rows q h = ∑ x : ZMod q, good h x := by
  rw [rows, ← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp (ZMod.finEquiv q).toEquiv]
  apply Finset.sum_congr rfl
  intro x _
  rw [← castHit]
  congr 1
  apply ZMod.val_injective
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt]
  cases q with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ q => rfl

theorem rowsMul {a b : ℕ} [NeZero a] [NeZero b] (hab : a.Coprime b) (h : ℕ) :
    rows (a*b) h = rows a h * rows b h := by
  let e := ZMod.chineseRemainder hab
  have hu (x : ZMod (a*b)) : IsUnit x ↔ IsUnit (e x) :=
    ⟨fun hx => hx.map e, fun hx => by simpa using hx.map e.symm⟩
  rw [countSum, countSum, countSum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type' (fun x y => good h x * good h y),
      ← Equiv.sum_comp e.toEquiv]
  apply Finset.sum_congr rfl
  intro x _
  simp only [good, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv, hu, map_add,
    map_natCast, Prod.isUnit_iff, Prod.fst_add, Prod.snd_add, Prod.fst_natCast, Prod.snd_natCast]
  split_ifs <;> first | ring1 | tauto

theorem primeRows {p : ℕ} (hp : p.Prime) (h : ℕ) :
    rows p h = (p : ℝ) - (if p ∣ h then 1 else 2) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [countSum]
  have eq (x : ZMod p) : good h x = 1 - (if x = 0 then 1 else 0) -
      (if (h : ZMod p) = 0 then 0 else if x = -(h : ZMod p) then 1 else 0) := by
    simp only [good, isUnit_iff_ne_zero, ne_eq, ← eq_neg_iff_add_eq_zero]
    split_ifs <;> first | norm_num; done | grind
  simp_rw [eq]
  by_cases hh : p ∣ h <;> simp [ZMod.natCast_eq_zero_iff, hh, Finset.sum_sub_distrib,
    ZMod.card]
  ring

theorem liftRows {p : ℕ} (_hp : p.Prime) (h k : ℕ) :
    rows (p^(k+1)) h = (p : ℝ)^k * rows p h := by
  have aux (m : ℕ) : (∑ x ∈ Finset.range (m*p), hit p h x) = (m : ℝ) * rows p h := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      rw [← castHit, ← castHit]
      simp
  rw [← Nat.cast_pow, ← aux, rows, pow_succ]
  apply Finset.sum_congr rfl
  intro x _
  simp [hit, ← pow_succ, Nat.coprime_pow_right_iff]

theorem localProduct (q h : ℕ) (hq : q ≠ 0) :
    rows q h / q = ∏ p ∈ q.primeFactors, (1 - (if p ∣ h then 1 else 2 : ℝ) / p) ∧
    scale q h = ∏ p ∈ q.primeFactors, factor p h := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => contradiction
  | prime_pow p n hp =>
    cases n with
    | zero => simp [scale, rows, hit]
    | succ k =>
      have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      have h2 := sub_ne_zero.mpr h1.ne'
      have h3 : (p : ℝ) ≠ 0 := by linarith
      rw [scale, Nat.primeFactors_prime_pow (by omega) hp, Finset.prod_singleton,
        Finset.prod_singleton, liftRows hp, primeRows hp, Nat.totient_prime_pow hp (by omega),
        Nat.succ_sub_one, Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one, Nat.cast_pow,
        Nat.cast_pow, pow_succ, factor]
      split <;> constructor <;> field_simp
      ring
  | coprime a b ha hb hab ia ib =>
    have na : a ≠ 0 := by omega
    have nb : b ≠ 0 := by omega
    let _ : NeZero a := ⟨na⟩
    let _ : NeZero b := ⟨nb⟩
    rw [Nat.primeFactors_mul na nb, Finset.prod_union hab.disjoint_primeFactors,
      Finset.prod_union hab.disjoint_primeFactors, ← (ia na).1, ← (ib nb).1, ← (ia na).2,
      ← (ib nb).2, scale, scale, scale, rowsMul hab, Nat.totient_mul hab, Nat.cast_mul,
      Nat.cast_mul]
    simp only [div_eq_mul_inv, mul_inv]
    constructor <;> ring

theorem examples30 : scale 30 0 = 15/4 ∧ scale 30 2 = 45/32 := by
  have pf : Nat.primeFactors 30 = {2,3,5} := by
    rw [show 30 = 2 * (3 * 5) by decide, Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide)]
    rw [Nat.prime_two.primeFactors, Nat.prime_three.primeFactors,
      (show Nat.Prime 5 by decide).primeFactors]
    decide
  rw [(localProduct 30 0 (by decide)).2, (localProduct 30 2 (by decide)).2, pf]
  norm_num [factor]

end
end SparseProgressionsJ4

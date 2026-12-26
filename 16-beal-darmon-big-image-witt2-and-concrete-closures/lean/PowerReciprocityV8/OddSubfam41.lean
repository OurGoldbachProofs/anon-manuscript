import PowerReciprocityV3.OddSymbols

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 47000000
set_option exponentiation.threshold 4096

namespace FortyOneFamily
open OddHilbert

def row41 : Entry := ⟨39737161,2923830,20,25,0⟩

theorem chart41 : singleClass 41 := by decide +kernel

theorem family41 {q : ℕ} (hq : q ≡ 2 [MOD 1681]) : forced 41 q :=
  forceZero chart41 (hq.pow _)

theorem split41 : witness 41 17467 78 90 38 4
    [26, 7, 22, 12, 40, 1, 39, 16, 37, 30, 28, 19, 17, 19, 14, 25, 11, 17, 13, 21,
      23, 17, 40, 18, 29, 12, 32, 17, 40, 38, 25, 8, 30, 11, 11, 21, 7, 3, 6, 5, 13] := by
  refine ⟨by norm_num, ?_⟩
  decide +kernel

theorem sign41 :
    squarePower 41 row41.q (base 41 row41.q row41.t) 512
      (exponent 41 row41) = monomial 41 8 := by decide +kernel

theorem exponent41 {K : Type*} [Field K] [CharP K row41.q] {ζ : K}
    (h : IsPrimitiveRoot ζ 41) (e : ℕ → ℕ)
    (he : ∀ i ∈ indices 41, (1 - (row41.t : K)*ζ^i) ^ exponent 41 row41 = (ζ^i)^(e i)) :
    ((indices 41).map e).sum % 41 = 8 := by
  have hf : exponent 41 row41 < 2^512 := by decide +kernel
  apply h.pow_inj (Nat.mod_lt _ (by decide)) (by decide)
  rw [reduceIndex h, ← weighted_eval (a := row41) h (by decide) (by decide)
    (by decide +kernel) e he, ← squarePower_eval h (by decide) _ 512 _ hf,
    sign41, monomial_eval (by decide : 8 < 41)]

theorem log41 (m : ℕ) : fieldLog 41 row41 m ↔ m = 25 := by
  constructor
  · rintro ⟨hQ, hl⟩
    let : Fact row41.q.Prime := ⟨hQ⟩
    obtain ⟨hm,ζ,h,e,he,hs⟩ := hl
    rw [exponent41 h e he] at hs
    exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_left_of_coprime
      (by decide : Nat.Coprime 41 20) (show 20*m ≡ 20*25 [MOD 41] from hs.symm)) hm (by decide)
  · rintro rfl
    have hq : row41.q.Prime := by norm_num [row41]
    let : Fact row41.q.Prime := ⟨hq⟩
    classical
    let K := GaloisField row41.q row41.f
    let : Fintype K := Fintype.ofFinite _
    have hc : Fintype.card K = row41.q ^ row41.f := by
      rw [← Nat.card_eq_fintype_card]
      exact GaloisField.card row41.q row41.f (by decide)
    have hd : 41 ∣ row41.q ^ row41.f - 1 := by decide +kernel
    have hp : Nat.Prime 41 := by decide
    have : Fact (Nat.Prime 41) := ⟨hp⟩
    have hu : 41 ∣ Fintype.card Kˣ := by rw [Fintype.card_units, hc]; exact hd
    obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card 41 hu
    have h : IsPrimitiveRoot (z : K) 41 := by
      apply IsPrimitiveRoot.coe_units_iff.mpr
      rw [← hz]
      exact IsPrimitiveRoot.orderOf z
    have hex (i : ℕ) (hi : i ∈ indices 41) :
        ∃ n < 41, ((z : K)^i)^n = (1 - (row41.t : K)*(z : K)^i)^exponent 41 row41 := by
      apply (h.pow_of_coprime i (indexCoprime hp hi).symm).eq_pow_of_pow_eq_one
      rw [← pow_mul, exponent, Nat.div_mul_cancel hd, ← hc]
      apply FiniteField.pow_card_sub_one_eq_one
      intro he
      have hj := congrArg (fun x : K => x^41) (sub_eq_zero.mp he).symm
      rw [mul_pow, ← pow_mul, Nat.mul_comm i 41, pow_mul, h.pow_eq_one,
        one_pow, mul_one, one_pow] at hj
      have hn : row41.t^41 ≡ 1 [MOD row41.q] :=
        (CharP.natCast_eq_natCast K row41.q).mp (by simpa using hj)
      exact (by decide : ¬ row41.t^41 ≡ 1 [MOD row41.q]) hn
    let e (i : ℕ) := if hi : i ∈ indices 41 then Classical.choose (hex i hi) else 0
    have he : ∀ i ∈ indices 41, (1 - (row41.t : K)*(z : K)^i)^exponent 41 row41 =
        ((z : K)^i)^(e i) := by
      intro i hi
      simp only [e, dite_eq_left hi]
      exact (Classical.choose_spec (hex i hi)).2.symm
    exact ⟨hq, by decide, ↑z, h, e, he, exponent41 h e he⟩

theorem obstruction41 :
    row41.q.Prime ∧ row41.q ≡ 2 [MOD 1681] ∧ row41.t^41 % row41.q = 2 ∧
    forced 41 row41.q ∧ ¬fieldLog 41 row41 0 := by
  exact ⟨by norm_num [row41], by decide, by decide, family41 (by decide),
    fun hz => (by decide : 0 ≠ 25) ((log41 0).mp hz)⟩

#print axioms chart41
#print axioms family41
#print axioms split41
#print axioms sign41
#print axioms exponent41
#print axioms log41
#print axioms obstruction41
end FortyOneFamily

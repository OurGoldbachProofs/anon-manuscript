import PowerReciprocityV3.OddConvolution
import Mathlib.FieldTheory.Finite.GaloisField

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace OddHilbert

variable {p A : ℕ} {a : Entry} {K : Type*} [Field K]

def logarithm (F : Type*) [Field F] (p : ℕ) (a : Entry) (m : ℕ) : Prop :=
  m < p ∧ ∃ ζ : F, IsPrimitiveRoot ζ p ∧ ∃ e : ℕ → ℕ,
    (∀ i ∈ indices p, (1 - (a.t : F)*ζ^i)^exponent p a = (ζ^i)^(e i)) ∧
    ((indices p).map e).sum % p = a.f*m % p

theorem indexPositive {i : ℕ} (hi : i ∈ indices p) : 0 < i := by
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
  exact Nat.succ_pos _

theorem indexCoprime (hp : p.Prime) {i : ℕ} (hi : i ∈ indices p) : p.Coprime i :=
  hp.coprime_iff_not_dvd.mpr fun hd => (indexBound hi).not_ge (Nat.le_of_dvd (indexPositive hi) hd)

theorem factorNonzero [CharP K a.q] {ζ : K} (h : IsPrimitiveRoot ζ p)
    (ha : valid p A a) {i : ℕ} (hi : i ∈ indices p) : 1 - (a.t : K)*ζ^i ≠ 0 := by
  obtain ⟨hq, _, _, _, _, _, _, _, _, _, _, ht⟩ := ha
  intro hz
  have h1 := (sub_eq_zero.mp hz).symm
  rcases ht with ht | ht
  · apply h.pow_ne_one_of_pos_of_lt (indexPositive hi).ne' (indexBound hi)
    simpa [ht] using h1
  · have hh := congrArg (fun x : K => x^p) h1
    change ((a.t : K)*ζ^i)^p = 1^p at hh
    rw [mul_pow, ← pow_mul, Nat.mul_comm i p, pow_mul, h.pow_eq_one,
      one_pow, mul_one, one_pow] at hh
    have hn : a.t^p ≡ 1 [MOD a.q] :=
      (CharP.natCast_eq_natCast K a.q).mp (by simpa using hh)
    exact ht (Eq.trans hn (Nat.mod_eq_of_lt hq))

theorem orderDvd (hp : p.Prime) (ha : valid p A a) : p ∣ a.q^a.f - 1 := by
  obtain ⟨_, _, _, _, _, _, h, _⟩ := ha
  apply Nat.ModEq.dvd'
  exact (Nat.mod_eq_of_lt hp.one_lt).trans h.symm

theorem existsRoot (F : Type*) [Field F] [Fintype F] (hp : p.Prime)
    (ha : valid p A a) (hc : Fintype.card F = a.q^a.f) :
    ∃ ζ : F, IsPrimitiveRoot ζ p := by
  have : Fact p.Prime := ⟨hp⟩
  classical
  have hd : p ∣ Fintype.card Fˣ := by
    rw [Fintype.card_units, hc]
    exact orderDvd hp ha
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card p hd
  refine ⟨↑z, IsPrimitiveRoot.coe_units_iff.mpr ?_⟩
  rw [← hz]
  exact IsPrimitiveRoot.orderOf z

theorem existsLogs [Fintype K] [CharP K a.q] {ζ : K} (h : IsPrimitiveRoot ζ p)
    (hp : p.Prime) (ha : valid p A a) (hc : Fintype.card K = a.q^a.f) :
    ∃ e : ℕ → ℕ, ∀ i ∈ indices p, (1 - (a.t : K)*ζ^i)^exponent p a = (ζ^i)^(e i) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hex (i : ℕ) (hi : i ∈ indices p) :
      ∃ n < p, (ζ^i)^n = (1 - (a.t : K)*ζ^i)^exponent p a := by
    apply (h.pow_of_coprime i (indexCoprime hp hi).symm).eq_pow_of_pow_eq_one
    rw [← pow_mul, exponent, Nat.div_mul_cancel (orderDvd hp ha), ← hc]
    exact FiniteField.pow_card_sub_one_eq_one _ (factorNonzero h ha hi)
  let e (i : ℕ) := if hi : i ∈ indices p then Classical.choose (hex i hi) else 0
  refine ⟨e, ?_⟩
  intro i hi
  simp only [e, dite_eq_left hi]
  exact (Classical.choose_spec (hex i hi)).2.symm

/-- The coefficient certificate computes the unique possible field exponent,
independently of the primitive root or the realization of the finite field. -/
theorem logarithm_iff (F : Type*) [Field F] [Fintype F] [CharP F a.q]
    (hp : p.Prime) (hi : indicesOK p) (ha : valid p A a) (hc : Fintype.card F = a.q^a.f)
    (m : ℕ) : logarithm F p a m ↔ m = a.E := by
  have hn := ha
  obtain ⟨_, _, _, _, hf, hfp, _, _, hE, _⟩ := hn
  constructor
  · rintro ⟨hm, ζ, h, e, he, hs⟩
    have hcop := hp.coprime_iff_not_dvd.mpr fun hd => hfp.not_ge (Nat.le_of_dvd hf hd)
    apply Nat.ModEq.eq_of_lt_of_lt _ hm hE
    exact Nat.ModEq.cancel_left_of_coprime hcop
      (hs.symm.trans (exponent_identity h hp.one_lt hi ha e he))
  · rintro rfl
    obtain ⟨ζ, h⟩ := existsRoot F hp ha hc
    obtain ⟨e, he⟩ := existsLogs h hp ha hc
    exact ⟨hE, ζ, h, e, he, exponent_identity h hp.one_lt hi ha e he⟩

def fieldLog (p : ℕ) (a : Entry) (m : ℕ) : Prop :=
  ∃ hq : a.q.Prime, letI : Fact a.q.Prime := ⟨hq⟩
                    logarithm (GaloisField a.q a.f) p a m

theorem fieldLog_iff (hp : p.Prime) (hi : indicesOK p) (ha : valid p A a)
    (hq : a.q.Prime) (m : ℕ) : fieldLog p a m ↔ m = a.E := by
  have : Fact a.q.Prime := ⟨hq⟩
  let F := GaloisField a.q a.f
  let : Fintype F := Fintype.ofFinite _
  have hf : a.f ≠ 0 := ha.2.2.2.2.1.ne'
  have hc : Fintype.card F = a.q ^ a.f := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card a.q a.f hf
  have h := logarithm_iff F hp hi ha hc m
  exact ⟨fun ⟨_, he⟩ => h.mp he, fun he => ⟨hq, h.mpr he⟩⟩

/-- Only the residue fields and the factor list enter this definition. The
candidate E and c components of the records play no role. -/
def fieldWeight (p : ℕ) (xs : List Entry) (L : ℕ) : Prop :=
  ∃ g : Entry → ℕ, (∀ a ∈ xs, fieldLog p a (g a)) ∧ (xs.map g).sum % p = L

theorem fieldWeight_iff (hp : p.Prime) (hi : indicesOK p) {xs : List Entry}
    (hv : ∀ a ∈ xs, valid p A a) (hq : ∀ a ∈ xs, a.q.Prime) (L : ℕ) :
    fieldWeight p xs L ↔ weight p xs = L := by
  constructor
  · rintro ⟨g, hg, hL⟩
    have he : xs.map g = xs.map Entry.E := by
      exact List.map_congr_left fun a ha =>
        (fieldLog_iff hp hi (hv a ha) (hq a ha) _).mp (hg a ha)
    rw [he] at hL
    exact hL
  · exact fun hL => ⟨Entry.E, fun a ha =>
      (fieldLog_iff hp hi (hv a ha) (hq a ha) _).mpr rfl, hL⟩

#print axioms indexPositive
#print axioms indexCoprime
#print axioms factorNonzero
#print axioms orderDvd
#print axioms existsRoot
#print axioms existsLogs
#print axioms logarithm_iff
#print axioms fieldLog_iff
#print axioms fieldWeight_iff
end OddHilbert

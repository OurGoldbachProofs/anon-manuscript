import Mathlib
import EffectivePCFAndArborealGalois.SquareClassCriterion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectivePCFAndArborealGalois.StollCongruences

export EffectivePCFAndArborealGalois.PreimageAction (quad)
export EffectivePCFAndArborealGalois.SquareClassCriterion (adjusted Full full_of_products)

def orbit (c : ℕ) : ℕ → ℕ
  | 0 => c
  | i+1 => orbit c i ^ 2 + c

theorem orbit_pos {c : ℕ} (hc : 0 < c) (i : ℕ) : 0 < orbit c i := by
  cases i with
  | zero => exact hc
  | succ n => rw [orbit]; omega

theorem orbit_eq (c i : ℕ) : (quad (0:ℚ) c)^[i] c = (orbit c i : ℚ) := by
  induction i with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, orbit]; simp [quad]

theorem positive_product {c : ℕ} (hc : 0 < c) {s : Finset ℕ}
    (h : IsSquare (∏ j ∈ s, adjusted 0 c 0 j)) :
    0 ∉ s ∧ IsSquare (∏ j ∈ s, orbit c j) := by
  have eq (j : ℕ) (hj : j ≠ 0) : adjusted 0 c 0 j = (orbit c j : ℚ) := by
    cases j with
    | zero => contradiction
    | succ n => rw [adjusted, sub_zero, orbit_eq]
  have nz : 0 ∉ s := by
    intro hm
    have hp : 0 < ∏ j ∈ s.erase 0, adjusted 0 c 0 j := by
      apply Finset.prod_pos
      intro j hj
      rw [eq j (Finset.mem_erase.mp hj).1]
      exact_mod_cast orbit_pos hc j
    have he := (Rat.isSquare_iff_even_factorization.mp h).1
    rw [← Finset.mul_prod_erase s _ hm, adjusted, zero_sub] at he
    exact (not_lt.mpr he) (mul_neg_of_neg_of_pos (by exact neg_neg_of_pos (by exact_mod_cast hc)) hp)
  refine ⟨nz, ?_⟩
  rw [← Rat.isSquare_natCast_iff, Nat.cast_prod, ← Finset.prod_congr (s₁ := s) rfl
    (fun j hj => eq j (fun e => nz (e ▸ hj)))]
  exact h

theorem three_mod_four {m : ℕ} (h : m % 4 = 3) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    obtain ⟨p, hp, t, ht⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    have e := h
    rw [ht, Nat.mul_mod] at e
    have cases4 : p%4 = 3 ∨ t%4 = 3 := by
      have b := Nat.mod_lt p (by decide : 0 < 4)
      have d := Nat.mod_lt t (by decide : 0 < 4)
      interval_cases p%4 <;> interval_cases t%4 <;> norm_num at *
    rcases cases4 with h3 | h3
    · exact ⟨p,hp,h3,⟨t,ht⟩⟩
    · have ht' : t < m := by nlinarith [hp.two_le, show 0 < t by omega]
      obtain ⟨q,hq,hq3,hqt⟩ := ih t ht' h3
      exact ⟨q,hq,hq3,ht.symm ▸ dvd_mul_of_dvd_right hqt p⟩

theorem orbit_one (n : ℕ) :
    orbit 1 (n+1) % 3 = 2 ∧ (orbit 1 (n+1) + orbit 1 (n+2)) % 4 = 3 := by
  have hr : orbit 1 (n+1) % 3 = 2 := by
    induction n with
    | zero => decide
    | succ n ih => rw [orbit, Nat.add_mod, Nat.pow_mod, ih]
  have he : orbit 1 (n+1) % 4 = 1 ∨ orbit 1 (n+1) % 4 = 2 := by
    clear hr
    induction n with
    | zero => decide
    | succ n ih =>
      rw [orbit, Nat.add_mod, Nat.pow_mod]
      rcases ih with h | h <;> rw [h] <;> decide
  refine ⟨hr, ?_⟩
  rw [show orbit 1 (n+2) = orbit 1 (n+1)^2+1 from rfl, Nat.add_mod, Nat.add_mod (_ ^ 2), Nat.pow_mod]
  rcases he with h | h <;> rw [h]

theorem orbit_two (n : ℕ) : orbit 2 (n+1) % 16 = 6 := by
  induction n with
  | zero => decide
  | succ n ih => rw [orbit, Nat.add_mod, Nat.pow_mod, ih]

theorem even_length {c : ℕ} (hc : c = 1 ∨ c = 2) (s : Finset ℕ) (hz : 0 ∉ s)
    (hs : IsSquare (∏ j ∈ s, orbit c j)) : Even s.card := by
  rcases hc with rfl | rfl
  · obtain ⟨y, hy⟩ := hs
    have h := congrArg (Nat.cast : ℕ → ZMod 3) hy
    rw [Nat.cast_prod, Nat.cast_mul] at h
    have e : (∏ j ∈ s, (orbit 1 j : ZMod 3)) = (-1 : ZMod 3)^s.card := by
      rw [← Finset.prod_const]
      apply Finset.prod_congr rfl
      intro j hj
      cases j with
      | zero => contradiction
      | succ j =>
        apply ZMod.val_injective
        rw [ZMod.val_natCast, (orbit_one j).1]
        rfl
    rcases Nat.even_or_odd s.card with he | ho
    · exact he
    · rw [e, ho.neg_pow, one_pow] at h
      exact False.elim ((by decide : ∀ x : ZMod 3, (-1 : ZMod 3) ≠ x*x) y h)
  · have h := Nat.isSquare_iff_even_factorization.mp hs 2 Nat.prime_two
    rw [Nat.factorization_prod (fun j _ => (orbit_pos (by decide : 0 < 2) j).ne'),
        Finsupp.finsetSum_apply] at h
    have he (j : ℕ) (hj : j ∈ s) : (orbit 2 j).factorization 2 = 1 := by
      cases j with
      | zero => contradiction
      | succ j =>
        have hj' := orbit_two j
        obtain ⟨t,ht⟩ : ∃ t, orbit 2 (j+1) = 2*t ∧ ¬ 2 ∣ t ∧ t ≠ 0 :=
          ⟨orbit 2 (j+1) / 2, by omega⟩
        rw [ht.1, Nat.factorization_mul (by decide) ht.2.2, Finsupp.add_apply,
          Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd ht.2.1, add_zero]
    simpa using (show Even (∑ _j ∈ s, 1 : ℕ) by rwa [Finset.sum_congr rfl he] at h)

theorem witness {c i : ℕ} (hc : c = 1 ∨ c = 2) (hi : i ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ orbit c i + orbit c (i+1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  rcases hc with rfl | rfl
  · exact three_mod_four (orbit_one n).2
  · have hd : (orbit 2 (n+1) + orbit 2 (n+2)) % 16 = 12 := by
      rw [Nat.add_mod, orbit_two, orbit_two]
    obtain ⟨p,hp,h3,he⟩ := three_mod_four (show
      ((orbit 2 (n+1) + orbit 2 (n+2)) / 4) % 4 = 3 by omega)
    exact ⟨p,hp,h3,dvd_trans he (show (orbit 2 (n+1) + orbit 2 (n+2)) / 4 ∣ orbit 2 (n+1) + orbit 2 (n+2) from ⟨4, by omega⟩)⟩

theorem modulus {c i p : ℕ} (hp : p.Prime) (h3 : p % 4 = 3)
    (hc : c = 1 ∨ c = 2) (h : p ∣ orbit c i + orbit c (i+1)) :
    (orbit c i : ZMod p) ≠ 0 ∧ ∀ j > i, (orbit c j : ZMod p) = -(orbit c i : ZMod p) := by
  have he := (ZMod.natCast_eq_zero_iff _ _).mpr h
  rw [Nat.cast_add, add_comm] at he
  have e := eq_neg_of_add_eq_zero_left he
  have hz : (orbit c i : ZMod p) ≠ 0 := by
    intro hm
    rw [orbit, Nat.cast_add, Nat.cast_pow, hm, zero_pow (by decide), zero_add, neg_zero] at e
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp e
    rcases hc with rfl | rfl
    · exact hp.not_dvd_one hd
    · rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2 <;> omega
  refine ⟨hz, fun j hj => ?_⟩
  induction j, hj using Nat.le_induction with
  | base => exact e
  | succ j _ ih =>
    rw [orbit, Nat.cast_add, Nat.cast_pow, ih, neg_sq]
    rw [orbit, Nat.cast_add, Nat.cast_pow] at e
    exact e

theorem stoll {c : ℕ} (hc : c = 1 ∨ c = 2) : Full 0 c 0 := by
  apply full_of_products
  intro s hs h
  obtain ⟨hz,hq⟩ := positive_product (show 0 < c by omega) h
  have he := even_length hc s hz hq
  let i := s.min' hs
  have hi : i ∈ s := s.min'_mem hs
  obtain ⟨p,hp,h3,hw⟩ := witness hc (show i ≠ 0 by intro h0; exact hz (h0 ▸ hi))
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hn,hm⟩ := modulus hp h3 hc hw
  obtain ⟨u,hu⟩ := hq
  have eq := congrArg (Nat.cast : ℕ → ZMod p) hu
  rw [Nat.cast_prod, Nat.cast_mul, ← sq, ← Finset.mul_prod_erase s _ hi] at eq
  have tail : (∏ j ∈ s.erase i, (orbit c j : ZMod p)) =
      (∏ _j ∈ s.erase i, -(orbit c i : ZMod p)) := by
    apply Finset.prod_congr rfl
    intro j hj
    obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp hj
    exact hm j (lt_of_le_of_ne (s.min'_le _ hj') (Ne.symm hne))
  rw [tail, Finset.prod_const, Finset.card_erase_of_mem hi] at eq
  obtain ⟨l,hl⟩ := he
  have hpos := Finset.card_pos.mpr hs
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
  rw [show s.card - 1 = 2*k+1 by omega, pow_succ, pow_mul, neg_sq] at eq
  refine ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (x := (u : ZMod p)) (show (orbit c i : ZMod p) ^ (k+1) ≠ 0 from
    pow_ne_zero _ hn) ?_ h3
  rw [← eq, pow_succ _ k, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm k]
  ring

theorem plus_one : Full 0 1 0 := by simpa using stoll (c := 1) (.inl rfl)

theorem plus_two : Full 0 2 0 := by simpa using stoll (c := 2) (.inr rfl)

end EffectivePCFAndArborealGalois.StollCongruences

#print axioms EffectivePCFAndArborealGalois.StollCongruences.orbit_pos
#print axioms EffectivePCFAndArborealGalois.StollCongruences.orbit_eq
#print axioms EffectivePCFAndArborealGalois.StollCongruences.positive_product
#print axioms EffectivePCFAndArborealGalois.StollCongruences.three_mod_four
#print axioms EffectivePCFAndArborealGalois.StollCongruences.orbit_one
#print axioms EffectivePCFAndArborealGalois.StollCongruences.orbit_two
#print axioms EffectivePCFAndArborealGalois.StollCongruences.even_length
#print axioms EffectivePCFAndArborealGalois.StollCongruences.witness
#print axioms EffectivePCFAndArborealGalois.StollCongruences.modulus
#print axioms EffectivePCFAndArborealGalois.StollCongruences.stoll
#print axioms EffectivePCFAndArborealGalois.StollCongruences.plus_one
#print axioms EffectivePCFAndArborealGalois.StollCongruences.plus_two

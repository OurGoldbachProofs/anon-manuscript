import Mathlib
import EffectiveWaringAndMahler.PowerLists

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveWaringAndMahler.DyadicPowers

def oddCount (l : List ℕ) := (l.map (fun x => x % 2)).sum

theorem countHead (x : ℕ) (l : List ℕ) :
    oddCount (x :: l) = x % 2 + oddCount l := by simp [oddCount]

theorem countLength (l : List ℕ) : oddCount l ≤ l.length := by
  induction l with
  | nil => simp [oddCount]
  | cons x l ih => rw [countHead, List.length_cons]; omega

theorem positiveCount {l : List ℕ} {x : ℕ} (hx : x ∈ l) (ho : ¬ 2 ∣ x) : 0 < oddCount l := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rw [countHead]
    rcases List.mem_cons.mp hx with rfl | h
    · omega
    · exact Nat.add_pos_right _ (ih h)

theorem oddLift (x r : ℕ) (hx : x % 2 = 1) (hr : 1 ≤ r) :
    ∃ t : ℕ, x^(2^r) = 1 + 2^(r+2)*t := by
  induction r, hr using Nat.le_induction with
  | base =>
    have he : x = 2*(x/2)+1 := by omega
    have ht : 2 ∣ (x/2)*(x/2+1) := by
      rcases (show 2 ∣ x/2 ∨ 2 ∣ x/2+1 by omega) with h | h
      · exact dvd_mul_of_dvd_left h _
      · exact dvd_mul_of_dvd_right h _
    obtain ⟨t,h⟩ := ht
    refine ⟨t, ?_⟩
    calc
      _ = (2*(x/2)+1)^2 := by
        rw [pow_one]
        conv => lhs; rw [he]
      _ = 1 + 4*((x/2)*(x/2+1)) := by ring
      _ = _ := by rw [h]; ring
  | succ r _ ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t+2^(r+1)*t^2, ?_⟩
    rw [pow_succ 2 r, pow_mul, ht]
    ring

theorem roomForEven {r : ℕ} (hr : 2 ≤ r) : r+2 ≤ 2^r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r _ ih => rw [pow_succ]; omega

theorem oneRoot (x r : ℕ) (hr : 2 ≤ r) : x^(2^r) ≡ x % 2 [MOD 2^(r+2)] := by
  rcases (show x%2 = 0 ∨ x%2 = 1 by omega) with h | h
  · rw [h, Nat.modEq_zero_iff_dvd]
    exact (Nat.pow_dvd_pow 2 (roomForEven hr)).trans
      (pow_dvd_pow_of_dvd (Nat.dvd_of_mod_eq_zero h) _)
  · obtain ⟨t,ht⟩ := oddLift x r h (by omega)
    rw [ht,h]
    exact (Nat.ModEq.refl 1).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))

theorem countMod (l : List ℕ) (r : ℕ) (hr : 2 ≤ r) :
    PowerLists.totalPower (2^r) l ≡ oddCount l [MOD 2^(r+2)] := by
  induction l with
  | nil => exact Nat.ModEq.refl 0
  | cons x l ih =>
    rw [PowerLists.sumHead,countHead]
    exact (oneRoot x r hr).add ih

/-- The local condition requires at least one unit at the prime being tested. -/
def primitiveLocal (k s : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ a : ℕ, 1 ≤ a → ∀ n : ℕ, ∃ l : List ℕ,
    l.length ≤ s ∧ PowerLists.totalPower k l ≡ n [MOD p^a] ∧ ∃ x ∈ l, ¬ p ∣ x

theorem gammaLower (r s : ℕ) (hr : 2 ≤ r) (hl : primitiveLocal (2^r) s) :
    2^(r+2) ≤ s := by
  obtain ⟨l,hs,he,x,hx,ho⟩ := hl 2 Nat.prime_two (r+2) (by omega) 0
  have hd := Nat.modEq_zero_iff_dvd.mp ((countMod l r hr).symm.trans he)
  exact (Nat.le_of_dvd (positiveCount hx ho) hd).trans ((countLength l).trans hs)

theorem evenDescent (l : List ℕ) (k : ℕ) (h : oddCount l = 0) :
    PowerLists.totalPower k l = 2^k * PowerLists.totalPower k (l.map fun x => x/2) := by
  induction l with
  | nil => simp [PowerLists.totalPower]
  | cons x l ih =>
    rw [countHead] at h
    have hx : x^k = 2^k*(x/2)^k := by
      rw [← mul_pow, Nat.mul_div_cancel' (by omega : 2 ∣ x)]
    rw [List.map_cons, PowerLists.sumHead, PowerLists.sumHead, hx, ih (by omega),mul_add]

theorem allSmallOdd (l : List ℕ) {k : ℕ} (h : oddCount l = l.length) (hs : PowerLists.totalPower k l < 3^k) :
    PowerLists.totalPower k l = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [countHead, List.length_cons] at h
    rw [PowerLists.sumHead] at hs ⊢
    have hc := countLength l
    have hx : x < 3 := by
      by_contra! hn
      have := Nat.pow_le_pow_left hn k
      omega
    rw [show x = 1 by omega, one_pow, ih (by omega) (by omega),List.length_cons]
    omega

theorem baseRoom {r : ℕ} (hr : 2 ≤ r) : 2 * 2^(r+2) ≤ 3^(2^r) := by
  have aux : ∀ k : ℕ, 2 ≤ k → 2 * 2^k ≤ 3^k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k _ ih => rw [pow_succ,pow_succ]; omega
  have h := roomForEven hr
  exact (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0 < 2) h)).trans
    (aux _ (by omega))

theorem missingBase {r : ℕ} (hr : 2 ≤ r) (l : List ℕ) (hl : l.length < 2^(r+2)) :
    PowerLists.totalPower (2^r) l ≠ 2 * 2^(r+2) - 1 := by
  intro he
  have hc := countMod l r hr
  have hb := countLength l
  have hp : 0 < 2^(r+2) := by positivity
  have hmod : PowerLists.totalPower (2^r) l ≡ 2^(r+2)-1 [MOD 2^(r+2)] := by
    rw [show PowerLists.totalPower (2^r) l = 2^(r+2)-1+2^(r+2) by omega]
    exact (Nat.ModEq.refl _).add (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
  have heq := (hc.symm.trans hmod).eq_of_lt_of_lt (by omega) (by omega)
  have hs := baseRoom hr
  have := allSmallOdd l (k := 2^r) (by omega) (by omega)
  omega

theorem descentFamily (r j : ℕ) (hr : 2 ≤ r) (l : List ℕ) (hl : l.length < 2^(r+2)) :
    PowerLists.totalPower (2^r) l ≠ (2 * 2^(r+2) - 1) * (2^(2^r))^j := by
  induction j generalizing l with
  | zero => simpa using missingBase hr l hl
  | succ j ih =>
    intro he
    rw [pow_succ (2^(2^r)) j, ← mul_assoc] at he
    have hd : 2^(r+2) ∣ PowerLists.totalPower (2^r) l :=
      he.symm ▸ dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (roomForEven hr)) _
    have hz := ((countMod l r hr).symm.trans
      (Nat.modEq_zero_iff_dvd.mpr hd)).eq_of_lt_of_lt ((countLength l).trans_lt hl)
        (by positivity)
    rw [evenDescent l _ hz,mul_comm (2^(2^r))] at he
    exact ih _ (by simpa using hl) (Nat.eq_of_mul_eq_mul_right (by positivity) he)

theorem eventualLower (r s : ℕ) (hr : 2 ≤ r) (h : PowerLists.eventual (2^r) s) :
    2^(r+2) ≤ s := by
  obtain ⟨N,hN⟩ := h
  have ht : 2 ≤ 2^(2^r) := Nat.one_lt_pow (by positivity) (by decide)
  have hc : 0 < 2*2^(r+2)-1 := by
    have : 0 < 2^(r+2) := by positivity
    omega
  have hlarge : N ≤ (2*2^(r+2)-1)*(2^(2^r))^N :=
    Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left ht _).trans
      (Nat.le_mul_of_pos_left _ hc))
  obtain ⟨l,hl,he⟩ := hN _ hlarge
  by_contra! hs
  exact descentFamily r N hr l (hl.trans_lt hs) he

theorem fourthDescent (j : ℕ) : ¬ PowerLists.represents 4 15 (31*16^j) := by
  rintro ⟨l,hl,he⟩
  exact descentFamily 2 j le_rfl l (by norm_num; omega) he

end EffectiveWaringAndMahler.DyadicPowers

#print axioms EffectiveWaringAndMahler.DyadicPowers.countHead
#print axioms EffectiveWaringAndMahler.DyadicPowers.countLength
#print axioms EffectiveWaringAndMahler.DyadicPowers.positiveCount
#print axioms EffectiveWaringAndMahler.DyadicPowers.oddLift
#print axioms EffectiveWaringAndMahler.DyadicPowers.roomForEven
#print axioms EffectiveWaringAndMahler.DyadicPowers.oneRoot
#print axioms EffectiveWaringAndMahler.DyadicPowers.countMod
#print axioms EffectiveWaringAndMahler.DyadicPowers.gammaLower
#print axioms EffectiveWaringAndMahler.DyadicPowers.evenDescent
#print axioms EffectiveWaringAndMahler.DyadicPowers.allSmallOdd
#print axioms EffectiveWaringAndMahler.DyadicPowers.baseRoom
#print axioms EffectiveWaringAndMahler.DyadicPowers.missingBase
#print axioms EffectiveWaringAndMahler.DyadicPowers.descentFamily
#print axioms EffectiveWaringAndMahler.DyadicPowers.eventualLower
#print axioms EffectiveWaringAndMahler.DyadicPowers.fourthDescent

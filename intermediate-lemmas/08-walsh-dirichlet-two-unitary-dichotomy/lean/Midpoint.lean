import Mathlib

noncomputable section
namespace WD
set_option autoImplicit false

abbrev N (p : ℕ) := 2 ^ p
def a (i : ℕ) := 1 + 4 * i

lemma five (n i j : ℕ) :
    5^i ≡ 5^j [MOD 4 * N n] ↔ i ≡ j [MOD N n] := by
  have h := @pow_eq_pow_iff_modEq _ _ (ZMod.unitFive (n := n+2)) j i
  rw [ZMod.orderOf_unitFive, Nat.add_sub_cancel] at h
  rw [show 4 * N n = 2^(n+2) by unfold N; ring, ← ZMod.natCast_eq_natCast_iff]
  simpa [← Units.val_inj, N] using h

lemma low (n i j : ℕ) :
    a i ≡ a j [MOD 4 * N n] ↔ i ≡ j [MOD N n] :=
  ⟨fun h => Nat.ModEq.mul_left_cancel' (by decide : 4 ≠ 0)
    (Nat.ModEq.add_left_cancel' 1 h), fun h => (h.mul_left' 4).add_left 1⟩

def digit (i : ℕ) := 5^i / 4
lemma expand (i : ℕ) : 5^i = a (digit i) := by
  have h : 5^i ≡ 1 [MOD 4] := by
    simpa using (show 5 ≡ 1 [MOD 4] by decide).pow i
  exact (Nat.mod_add_div (5^i) 4).symm.trans (by rw [show 5^i % 4 = 1 from h]; rfl)

lemma existsLog (n x : ℕ) : ∃ i, 5^i ≡ a x [MOD 4 * N n] := by
  let f : Fin (N n) → Fin (N n) := fun i => ⟨digit i % N n, Nat.mod_lt _ (by positivity)⟩
  have inj : Function.Injective f := by
    intro i j h
    apply Fin.ext
    apply Nat.ModEq.eq_of_lt_of_lt _ i.isLt j.isLt
    rw [← five, expand, expand, low]
    exact congrArg Fin.val h
  obtain ⟨i, hi⟩ := (Finite.surjective_of_injective inj)
    ⟨x % N n, Nat.mod_lt _ (by positivity)⟩
  refine ⟨i, ?_⟩
  rw [expand, low]
  exact congrArg Fin.val hi

def log5 (n x : ℕ) := (existsLog n x).choose
lemma spec (n x : ℕ) : 5^(log5 n x) ≡ a x [MOD 4 * N n] :=
  (existsLog n x).choose_spec

lemma log_mod (n x y : ℕ) :
    log5 n x ≡ log5 n y [MOD N n] ↔ x ≡ y [MOD N n] := by
  rw [← five, ← low]
  exact ⟨fun h => (spec n x).symm.trans (h.trans (spec n y)),
    fun h => (spec n x).trans (h.trans (spec n y).symm)⟩

lemma lift (n : ℕ) : ∃ d, Odd d ∧ 5^(N n) = a (N n * d) := by
  induction n with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨d, hd, he⟩ := ih
    refine ⟨d + 2 * (N n * d^2), hd.add_even (even_two_mul _), ?_⟩
    rw [show N (n+1) = N n * 2 from pow_succ _ _, pow_mul, he]
    unfold a
    ring

lemma cop (n x : ℕ) (hx : Odd x) : (N n).Coprime x :=
  ((Nat.coprime_two_right.mpr hx).pow_right n).symm

lemma oddA (i : ℕ) : Odd (a i) := ⟨2*i, by unfold a; ring⟩

def d (q : ℕ) := (lift q).choose
lemma slope_exists (p q i : ℕ) : ∃ c, a i * d q * c ≡ 1 [MOD N (p+1)] := by
  let u := ((ZMod.isUnit_iff_coprime _ _).mpr
    (cop (p+1) _ ((oddA i).mul (lift q).choose_spec.1)).symm).unit
  refine ⟨(↑(u⁻¹) : ZMod (N (p+1))).val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_one]
  exact u.mul_inv

def c (p q i : ℕ) := (slope_exists p q i).choose
lemma invSlope (p q i : ℕ) : a i * d q * c p q i ≡ 1 [MOD N (p+1)] :=
  (slope_exists p q i).choose_spec

lemma oddC (p q i : ℕ) : Odd (c p q i) := by
  have h := (invSlope p q i).of_dvd (show 2 ∣ N (p+1) from dvd_pow_self _ (by lia))
  rw [Nat.odd_iff]
  by_contra hn
  have hz : c p q i % 2 = 0 := by lia
  unfold Nat.ModEq at h
  rw [Nat.mul_mod, hz] at h
  simp at h

lemma square_zero (p q y : ℕ) (hp : p ≤ q+1) :
    4 * N (q+(p+1)) ∣ (4 * N q * y)^2 := by
  have h : 4 * N (q+(p+1)) ∣ (4 * N q)^2 := by
    rw [show 4 * N (q+(p+1)) = 2^(2+(q+(p+1))) by unfold N; rw [pow_add 2 2]; rfl,
      show 4 * N q = 2^(2+q) by unfold N; rw [pow_add]; rfl, ← pow_mul]
    exact pow_dvd_pow _ (by lia)
  rw [mul_pow]
  exact h.mul_right _

lemma linear (p q t : ℕ) (hp : p ≤ q+1) :
    (5^N q)^t ≡ 1 + 4 * N q * d q * t [MOD 4 * N (q+(p+1))] := by
  induction t with
  | zero => simp; exact Nat.ModEq.rfl
  | succ t ih =>
    rw [pow_succ]
    refine (ih.mul_right _).trans ?_
    rw [(lift q).choose_spec.2]
    change (1 + 4*N q*d q*t) * a (N q*d q) ≡ _ [MOD _]
    rw [show (1 + 4*N q*d q*t) * a (N q*d q) =
        (4*N q*d q)^2*t + (1 + 4*N q*d q*(t+1)) by unfold a; ring]
    exact (Nat.modEq_zero_iff_dvd.mpr ((square_zero p q (d q) hp).mul_right t)).add_right _
      |>.trans (by rw [zero_add])

abbrev u (p q i : ℕ) := log5 (q+(p+1)) i

theorem midpoint (p q i y : ℕ) (hp : p ≤ q+1) :
    u p q (i + N q*y) ≡ u p q i + N q*(c p q i*y) [MOD N (q+(p+1))] := by
  rw [← five, pow_add, pow_mul]
  refine (spec _ _).trans (Nat.ModEq.trans ?_ ((spec _ _).mul (linear p q _ hp)).symm)
  have h := ((invSlope p q i).mul_right y).mul_left' (4*N q)
  rw [show 4*N q*N (p+1) = 4*N (q+(p+1)) by unfold N; rw [pow_add]; ring] at h
  convert (h.add_left (a i)).symm using 1 <;> unfold a <;> ring

lemma injectU (p q i j : ℕ) (h : u p q i ≡ u p q j [MOD N q]) :
    i ≡ j [MOD N q] := by
  have dv : 4*N q ∣ 4*N (q+(p+1)) :=
    Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (by lia))
  exact (low q i j).mp (((spec _ i).of_dvd dv).symm.trans
    (((five q _ _).mpr h).trans ((spec _ j).of_dvd dv)))

end WD

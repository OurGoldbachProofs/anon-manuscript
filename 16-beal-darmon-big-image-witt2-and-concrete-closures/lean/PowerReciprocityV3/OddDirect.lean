import PowerReciprocityV3.OddHilbert

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

namespace OddHilbert

theorem single7 : singleClass 7 := by decide +kernel

theorem seventh541 : direct 7 test7 := by
  refine direct_of_valid single7 (by norm_num [test7]) ?_ ?_ ?_ valid7 ?_ <;> decide +kernel

/-- At the class of 2 the zero representative collides with two other
representatives. The signed lifts of 16 and 22 at 23 are -7 and -1. -/
theorem collisions :
    (List.range 19).filter (fun i => decide (wild 19 2 2 i 1)) = [0,3,6] ∧
    (List.range 23).filter (fun i => decide (wild 23 2 2 i 1)) = [0,16,22] := by
  decide +kernel

/-- For b = 1 we can normalize by x. Both possible representatives have
norm of absolute value one. -/
def unitCharts (p q : ℕ) : Prop :=
  ∀ x y z : ℤ, IsCoprime x y → x^p - (2:ℕ)*y^p = q*z^p →
    IsUnit (x : ZMod (p*p)) ∧ IsUnit (z : ZMod (p*p)) ∧
      ((p : ℤ) ∣ y ∨ y ≡ x [ZMOD ↑p])

theorem unitCharts_of_guard {p A B q : ℕ} (hp : Nat.Prime p)
    (ha : (2 : ZMod (p*p)) * A = 1) (hb : (A : ZMod (p*p))*q + B = 0)
    (hg : guard p A B)
    (ht : ∀ i ∈ List.range (p*p), wild p A B i 1 → i % p = 0 ∨ i % p = 1) :
    unitCharts p q := by
  intro x y z hxy he
  have : Fact p.Prime := ⟨hp⟩
  have hh := hxy.symm.map (Int.castRingHom (ZMod (p*p)))
  have hn := congrArg (Int.cast : ℤ → ZMod (p*p)) he
  push_cast at hn
  have he' : (y : ZMod (p*p)) ^ p = A * (x : ZMod (p*p)) ^ p + B * (z : ZMod (p*p)) ^ p := by
    linear_combination -(A : ZMod (p*p)) * hn - (y : ZMod (p*p)) ^ p * ha -
      (z : ZMod (p*p)) ^ p * hb
  obtain ⟨hx,hz,i,hi,hw,hy⟩ := normalize hp hg hh he'
  refine ⟨hx, hz, ?_⟩
  have hpp : (p : ℤ) ∣ ↑(p*p) := Int.natCast_dvd_natCast.mpr (dvd_mul_right _ _)
  have hi' : y ≡ x*i [ZMOD ↑(p*p)] := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_mul, Int.cast_natCast]
    exact hy
  have h := hi'.of_dvd hpp
  rcases ht i (List.mem_range.mpr hi) hw with h₀ | h₁
  · left
    have h₂ := Int.natCast_modEq_iff.mpr (show i ≡ 0 [MOD p] from h₀)
    rw [Nat.cast_zero] at h₂
    have hd := h.trans (h₂.mul_left x)
    rw [mul_zero] at hd
    exact Int.modEq_zero_iff_dvd.mp hd
  · right
    have h₂ := Int.natCast_modEq_iff.mpr
      (show i ≡ 1 [MOD p] from h₁.trans (Nat.mod_eq_of_lt hp.one_lt).symm)
    rw [Nat.cast_one] at h₂
    simpa using h.trans (h₂.mul_left x)

def unitDirect (p : ℕ) (a : Entry) : Prop :=
  p.Prime ∧ a.q.Prime ∧ a.t ^ p % a.q = 2 % a.q ∧
    (∀ u : ℕ, u^p % a.q = 2 % a.q → u % a.q = a.t) ∧
    unitCharts p a.q ∧ (∀ m, fieldLog p a m ↔ m = a.E) ∧ ¬fieldLog p a 0

theorem unitDirect_of_valid {p : ℕ} {a : Entry} (hp : p.Prime) (hq : a.q.Prime)
    (hu : unitCharts p a.q) (hc : p.Coprime (a.q-1)) (hi : indicesOK p)
    (ha : valid p 2 a) (hne : 0 ≠ a.E) : unitDirect p a := by
  have hf := fieldLog_iff hp hi ha hq
  exact ⟨hp, hq, ha.2.2.2.1, fun _ => leftRoot hp hq ha hc,
    hu, hf, fun hz => hne ((hf 0).mp hz)⟩

theorem nineteenth389 : unitDirect 19 test19 := by
  refine unitDirect_of_valid (by decide) (by norm_num [test19]) ?_ (by decide)
    (by decide +kernel) valid19 (by decide)
  apply unitCharts_of_guard (A := 181) (B := 347) <;> decide +kernel

theorem twentyThird81967 : unitDirect 23 test23 := by
  refine unitDirect_of_valid (by decide) (by norm_num [test23]) ?_ (by decide)
    (by decide +kernel) valid23 (by decide)
  apply unitCharts_of_guard (A := 265) (B := 14) <;> decide +kernel

#print axioms single7
#print axioms seventh541
#print axioms collisions
#print axioms unitCharts_of_guard
#print axioms unitDirect_of_valid
#print axioms nineteenth389
#print axioms twentyThird81967
end OddHilbert

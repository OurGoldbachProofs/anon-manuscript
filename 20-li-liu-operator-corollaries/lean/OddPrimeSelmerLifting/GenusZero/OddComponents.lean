import OddPrimeSelmerLifting.GenusZero.Assembly
import OddPrimeSelmerLifting.GenusZero.Frobenius

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddPrimeSelmerLifting.GenusZero.OddComponents

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable (T : V →ₗ[K] V)

/-- The value of an annihilator on a character line. -/
def Kills (a b : K) := ∀ v : V, T v = a • v → b • v = 0

theorem no_line {a b : K} (kill : Kills T a b) (nz : b ≠ 0) {v : V}
    (e : T v = a • v) : v = 0 :=
  (smul_eq_zero.mp (kill v e)).resolve_left nz

/-- Project to the a-eigenspace of an operator whose cube acts as
complex conjugation on the odd part of a cyclic sextic field. -/
theorem project {a b : K} (root : a^3 = -1) (kill : Kills T a b) (nz : b ≠ 0)
    {v : V} (odd : T (T (T v)) = -v) :
    T (T v) + a • T v + a^2 • v = 0 := by
  apply no_line T kill nz
  rw [map_add, map_add, map_smul, map_smul, odd, smul_add, smul_add, smul_smul,
    smul_smul, ← sq, ← pow_succ', root, neg_one_smul]
  abel

/-- When two odd characters are excluded, the entire odd part
transforms by the remaining character. -/
theorem isolate {a b c d : K} (ha : a^3 = -1) (hb : b^3 = -1) (ne : a ≠ b)
    (ac : Kills T a c) (bd : Kills T b d) (hc : c ≠ 0) (hd : d ≠ 0)
    {v : V} (odd : T (T (T v)) = -v) : T v = (-(a+b)) • v := by
  have h : (a-b) • (T v + (a+b) • v) = 0 := by
    rw [smul_add, smul_smul, mul_comm (a-b), ← sq_sub_sq, sub_smul, sub_smul]
    have hx := project T ha ac hc odd
    have hy := project T hb bd hd odd
    calc
      _ = (T (T v) + a • T v + a^2 • v) - (T (T v) + b • T v + b^2 • v) := by abel
      _ = 0 := by rw [hx, hy, sub_self]
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ne))

section
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
variable {W : Type} [AddCommGroup W] [Module (ZMod 13) W]

theorem sextic (S : W →ₗ[ZMod 13] W) (quadratic : Kills S (12 : ZMod 13) (8 : ZMod 13))
    (other : Kills S (4 : ZMod 13) (2 : ZMod 13)) (odd : ∀ v : W, S (S (S v)) = -v) (v : W) :
    S v = (10 : ZMod 13) • v := by
  have h := isolate S (by decide : (12 : ZMod 13)^3 = -1)
    (by decide : (4 : ZMod 13)^3 = -1) (by decide)
    quadratic other (by decide) (by decide) (odd v)
  rw [show -((12 : ZMod 13)+4) = 10 by decide] at h
  exact h

end

theorem prime_pairs :
    2017 % 440 = 4217 % 440 ∧ 241 % 728 = 6793 % 728 ∧
    1153 % 2184 = 5521 % 2184 ∧ 4950 % 13 ≠ 0 ∧
    60970 = 13*4690 ∧ 4690 % 13 ≠ 0 := by decide

theorem split_generator :
    let a : ℤ := 89662221885377
    let b : ℤ := -2149666498209
    a^2+a*b-1698*b^2 = -2 ∧ (2*a+b)%13 = 0 ∧ 6793 = 4*1698+1 := by decide

/-- The dyadic exclusion from the tame index and the conductor parity. -/
theorem dyadic (e delta conductor components : ℕ)
    (inertia : e ∣ 6) (good : 12 ∣ e*delta) (even : Even conductor)
    (ogg : components + conductor = delta+1) :
    components ≠ 2 ∧ components ≠ 8 := by
  have h : 12 ∣ 6*delta := good.trans (Nat.mul_dvd_mul_right inertia delta)
  obtain ⟨k,hk⟩ := even
  omega

end OddPrimeSelmerLifting.GenusZero.OddComponents

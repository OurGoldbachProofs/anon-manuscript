module
public import EffectiveModularCurvesAndIsogenies.CongruenceIndex
public import EffectiveModularCurvesAndIsogenies.CuspDivisorSum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveModularCurvesAndIsogenies
open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup ModularGroup
open scoped MatrixGroups

abbrev Sheets (n : ℕ) := SL(2, ℤ) ⧸ Gamma0 n
abbrev ParabolicOrbits (n : ℕ) := MulAction.orbitRel.Quotient (Subgroup.zpowers T) (Sheets n)

def cuspOf (n : ℕ) (A : SL(2, ℤ)) : ParabolicOrbits n :=
  Quotient.mk _ (QuotientGroup.mk A : Sheets n)

theorem primitive_column (A : SL(2, ℤ)) : IsCoprime (A 1 0) (A 0 0) := by
  have h := A.property
  rw [Matrix.det_fin_two] at h
  exact ⟨-A 0 1,A 1 1,by linear_combination h⟩

theorem sheet_eq (n : ℕ) (A B : SL(2, ℤ)) :
    (QuotientGroup.mk A : Sheets n) = QuotientGroup.mk B ↔
      (n : ℤ) ∣ A 0 0 * B 1 0 - A 1 0 * B 0 0 := by
  rw [QuotientGroup.eq, Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd, coe_mul,
    (Matrix.two_mul_expl _ _).2.2.1, SL2_inv_expl]
  simp [sub_eq_neg_add, neg_mul]

theorem parabolic_eq (n : ℕ) (A B : SL(2, ℤ)) :
    cuspOf n A = cuspOf n B ↔
      ∃ k : ℤ, (n : ℤ) ∣ (B 0 0 + k*B 1 0) * A 1 0 - B 1 0 * A 0 0 := by
  have eq (k : ℤ) :
      (QuotientGroup.mk (T^k * B) : Sheets n) = QuotientGroup.mk A ↔
        (n : ℤ) ∣ (B 0 0 + k*B 1 0) * A 1 0 - B 1 0 * A 0 0 := by
    rw [sheet_eq, coe_mul, coe_T_zpow, (Matrix.two_mul_expl _ _).1,
      (Matrix.two_mul_expl _ _).2.2.1]
    simp
  unfold cuspOf
  rw [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨g,hg⟩,h⟩
    obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    exact ⟨k,(eq k).mp h⟩
  · rintro ⟨k,h⟩
    exact ⟨⟨_,Subgroup.mem_zpowers_iff.mpr ⟨k,rfl⟩⟩,(eq k).mpr h⟩

theorem cusp_denominator {n d e : ℕ} {A B : SL(2, ℤ)}
    (ha : A 1 0 = d) (hb : B 1 0 = e) (hd : d ∣ n)
    (h : cuspOf n A = cuspOf n B) : d ∣ e := by
  obtain ⟨k,hk⟩ := (parabolic_eq n B A).mp h.symm
  rw [ha,hb] at hk
  have hc := primitive_column A
  rw [ha] at hc
  apply Int.natCast_dvd_natCast.mp
  apply (hc.add_mul_right_right k).dvd_of_dvd_mul_left
  exact (dvd_sub_left (dvd_mul_right (d:ℤ) (B 0 0))).mp
    (dvd_trans (Int.natCast_dvd_natCast.mpr hd) hk)

theorem cusp_numerator {n d : ℕ} {A B : SL(2, ℤ)}
    (ha : A 1 0 = d) (hb : B 1 0 = d) (hd : d ∈ n.divisors)
    (h : cuspOf n A = cuspOf n B) :
    (B 0 0 : ZMod (Nat.gcd d (n/d))) = A 0 0 := by
  obtain ⟨k,hk⟩ := (parabolic_eq n A B).mp h
  have hd' := Nat.pos_of_mem_divisors hd
  have hn : (n:ℤ) = d * (↑(n/d) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1).symm
  rw [ha,hb,hn,mul_comm (_+_),← mul_sub,
    mul_dvd_mul_iff_left (by positivity : (d:ℤ) ≠ 0)] at hk
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hg := dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right d (n/d))) hk
  rw [add_sub_right_comm] at hg
  exact (dvd_add_left (dvd_mul_of_dvd_right
    (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left d (n/d))) k)).mp hg

theorem normalize_denominator (n : ℕ) (hn : 0 < n) (y : ℤ) :
    ∃ d ∈ n.divisors, ∃ c : ℤ, y = d*c ∧ IsCoprime (↑(n/d) : ℤ) c := by
  let d := y.gcd n
  have hd : d ∈ n.divisors := Nat.mem_divisors.mpr
    ⟨Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _),hn.ne'⟩
  have hn' : (n:ℤ) = d * (↑(n/d) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1).symm
  obtain ⟨c,hc⟩ : (d:ℤ) ∣ y := Int.gcd_dvd_left _ _
  refine ⟨d,hd,c,hc,IsCoprime.symm (Int.isCoprime_iff_gcd_eq_one.mpr ?_)⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors hd)
  calc
    _ = ((d:ℤ)*c).gcd ((d:ℤ)*(↑(n/d) : ℤ)) := by rw [Int.gcd_mul_left, Int.natAbs_natCast]
    _ = d*1 := by rw [← hc, ← hn', mul_one]

theorem move_cusp {n d : ℕ} {A B : SL(2, ℤ)} {c : ℤ}
    (ha : A 1 0 = d) (hb : B 1 0 = d*c) (hd : d ∣ n)
    (hc : IsCoprime (↑(n/d) : ℤ) c)
    (h : (B 0 0 : ZMod (Nat.gcd d (n/d))) = c * (A 0 0 : ZMod (Nat.gcd d (n/d)))) :
    cuspOf n A = cuspOf n B := by
  rw [← Int.cast_mul, ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  let m := (↑(n/d) : ℤ)
  have hg := Int.gcd_eq_gcd_ab d m
  rw [Int.gcd_eq_natAbs, Int.natAbs_natCast, show m.natAbs = n/d by exact Int.natAbs_natCast (n/d)] at hg
  obtain ⟨z,hz⟩ := h
  rw [hg] at hz
  obtain ⟨r,s,hs⟩ := hc
  have hn : (n:ℤ) = d * m := by unfold m; exact_mod_cast (Nat.mul_div_cancel' hd).symm
  rw [parabolic_eq, ha, hb, hn]
  refine ⟨-((d:ℤ).gcdA m)*s*z, ((d:ℤ).gcdB m + (d:ℤ).gcdA m * d * r)*z, ?_⟩
  change r*m + s*c = 1 at hs
  linear_combination (d:ℤ)*hz - (d:ℤ)^2*(d:ℤ).gcdA m*z*hs

#print axioms primitive_column
#print axioms sheet_eq
#print axioms parabolic_eq
#print axioms cusp_denominator
#print axioms cusp_numerator
#print axioms normalize_denominator
#print axioms move_cusp
end EffectiveModularCurvesAndIsogenies

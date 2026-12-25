import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! The ring ℤ[ω], ω² + ω + 1 = 0, in the integral basis 1, ω.
The Euclidean algorithm uses balanced integer remainders in both coordinates. -/

namespace Eisenstein

abbrev IntRing := QuadraticAlgebra ℤ (-1) (-1)
open QuadraticAlgebra

theorem norm_formula (a : IntRing) : a.norm = a.re ^ 2 - a.re * a.im + a.im ^ 2 := by
  rw [norm_def]; ring

theorem coord_bound (a : IntRing) : a.re ^ 2 + a.im ^ 2 ≤ 2 * a.norm := by
  rw [norm_formula]
  linarith only [sq_nonneg (a.re - a.im)]

theorem norm_nonneg (a : IntRing) : 0 ≤ a.norm := by
  linarith only [coord_bound a, sq_nonneg a.re, sq_nonneg a.im]

theorem norm_pos {a : IntRing} (h : a ≠ 0) : 0 < a.norm := by
  by_contra! hx
  have hx' := coord_bound a
  apply h
  apply QuadraticAlgebra.ext
  · exact sq_eq_zero_iff.mp (show a.re ^ 2 = 0 by
      linarith only [hx, hx', sq_nonneg a.re, sq_nonneg a.im])
  · exact sq_eq_zero_iff.mp (show a.im ^ 2 = 0 by
      linarith only [hx, hx', sq_nonneg a.re, sq_nonneg a.im])

theorem norm_abs (a : IntRing) : (a.norm.natAbs : ℤ) = a.norm :=
  Int.natAbs_of_nonneg (norm_nonneg a)

theorem norm_mul_star (a : IntRing) : (a.norm : IntRing) = a * star a :=
  algebraMap_norm_eq_mul_star a

theorem balanced_square (x : ℤ) {n : ℕ} (hn : 0 < n) :
    4 * (x.bmod n) ^ 2 ≤ (n : ℤ) ^ 2 := by
  have h := Int.le_bmod (x := x) hn
  have k := Int.bmod_lt (x := x) hn
  have hp : 0 ≤ (n : ℤ) - 2 * x.bmod n := by omega
  have hm : 0 ≤ (n : ℤ) + 2 * x.bmod n := by omega
  linarith only [mul_nonneg hp hm]

def quotient (a b : IntRing) : IntRing :=
  ⟨(a * star b).re.bdiv b.norm.natAbs, (a * star b).im.bdiv b.norm.natAbs⟩

theorem quotient_identity (a b : IntRing) :
    (a - b * quotient a b) * star b =
      ⟨(a * star b).re.bmod b.norm.natAbs, (a * star b).im.bmod b.norm.natAbs⟩ := by
  rw [sub_mul, mul_right_comm b, ← norm_mul_star]
  apply QuadraticAlgebra.ext <;>
    simp only [re_sub, im_sub, re_mul, im_mul, re_intCast, im_intCast, quotient,
      Int.bmod_eq_self_sub_mul_bdiv, norm_abs, zero_mul, mul_zero, Int.cast_id, add_zero]

theorem remainder_strict (a : IntRing) {b : IntRing} (hb : b ≠ 0) :
    (a - b * quotient a b).norm.natAbs < b.norm.natAbs := by
  let n := b.norm.natAbs
  have hn : 0 < n := Int.natAbs_pos.mpr (norm_pos hb).ne'
  have h : ((a - b * quotient a b) * star b).norm < (n : ℤ) ^ 2 := by
    rw [quotient_identity, norm_formula]
    change (a * star b).re.bmod n ^ 2 - (a * star b).re.bmod n * (a * star b).im.bmod n +
      (a * star b).im.bmod n ^ 2 < (n : ℤ) ^ 2
    linarith only [balanced_square (a * star b).re hn, balanced_square (a * star b).im hn,
      sq_nonneg ((a * star b).re.bmod n + (a * star b).im.bmod n),
      pow_pos (show 0 < (n : ℤ) by omega) 2]
  dsimp [n] at h
  rw [map_mul, norm_star, norm_abs, sq] at h
  apply Int.ofNat_lt.mp
  rw [norm_abs, norm_abs]
  exact lt_of_mul_lt_mul_right h (norm_nonneg b)

scoped instance euclidean : EuclideanDomain IntRing where
  quotient := quotient
  remainder := fun a b => a - b * quotient a b
  quotient_zero := by intro a; simp [quotient]
  quotient_mul_add_remainder_eq := fun a b => by ring
  r := _
  r_wellFounded := (measure fun a : IntRing => a.norm.natAbs).wf
  remainder_lt := remainder_strict
  mul_left_not_lt := by
    intro a b hb
    change ¬(a * b).norm.natAbs < a.norm.natAbs
    rw [map_mul, Int.natAbs_mul]
    exact not_lt.mpr (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr (norm_pos hb).ne'))

theorem unit_iff {a : IntRing} : IsUnit a ↔ a.norm = 1 := by
  rw [isUnit_iff_norm_isUnit, Int.isUnit_iff_natAbs_eq]
  have := norm_nonneg a
  omega

theorem norm_of_associated {a b : IntRing} (h : Associated a b) : a.norm = b.norm := by
  rcases h with ⟨u, rfl⟩
  rw [map_mul, unit_iff.mp u.isUnit, mul_one]

/-- The six elements in the orbit of 1 under ±1, ±ω, ±ω². -/
def Six (u : IntRing) : Prop :=
  u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ ∨ u = ⟨-1, -1⟩ ∨ u = ⟨1, 1⟩

theorem six_iff {u : IntRing} : Six u ↔ u.norm = 1 := by
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl
  · intro h
    rcases u with ⟨x, y⟩
    have hxy := coord_bound (⟨x, y⟩ : IntRing)
    rw [h] at hxy
    change x ^ 2 + y ^ 2 ≤ 2 * 1 at hxy
    have hx : -1 ≤ x ∧ x ≤ 1 := by
      constructor <;> by_contra! h' <;> nlinarith only [hxy, h', sq_nonneg y]
    have hy : -1 ≤ y ∧ y ≤ 1 := by
      constructor <;> by_contra! h' <;> nlinarith only [hxy, h', sq_nonneg x]
    obtain ⟨hx₁, hx₂⟩ := hx
    obtain ⟨hy₁, hy₂⟩ := hy
    interval_cases x <;> interval_cases y <;> revert h <;> unfold Six <;> decide

/-- A half-open fundamental sector. -/
def Sector (a : IntRing) : Prop := 0 ≤ a.im ∧ a.im < a.re

theorem rotate {a : IntRing} (h : a ≠ 0) :
    ∃ ε b : IntRing, Six ε ∧ Sector b ∧ a = ε * b := by
  have aux (u : IntRing) (hu : u.norm = 1) (hs : Sector (u * a)) :
      ∃ ε b : IntRing, Six ε ∧ Sector b ∧ a = ε * b := by
    refine ⟨star u, u * a, six_iff.mpr (by rw [norm_star, hu]), hs, ?_⟩
    rw [← mul_assoc, mul_comm (star u), ← norm_mul_star, hu, Int.cast_one, one_mul]
  have h0 : a.re ≠ 0 ∨ a.im ≠ 0 := by
    by_contra! he
    exact h (QuadraticAlgebra.ext he.1 he.2)
  by_cases h₁ : Sector a
  · exact ⟨1, a, Or.inl rfl, h₁, (one_mul _).symm⟩
  by_cases h₂ : Sector (-a)
  · exact ⟨-1, -a, Or.inr (Or.inl rfl), h₂, by simp⟩
  by_cases h₃ : Sector ((⟨0,1⟩ : IntRing) * a)
  · exact aux _ rfl h₃
  by_cases h₄ : Sector ((⟨0,-1⟩ : IntRing) * a)
  · exact aux _ rfl h₄
  by_cases h₅ : Sector ((⟨1,1⟩ : IntRing) * a)
  · exact aux _ rfl h₅
  apply aux ⟨-1,-1⟩ rfl
  simp [Sector] at h₁ h₂ h₃ h₄ h₅ ⊢
  omega

theorem primitive_factor {u a : IntRing} (h : IsCoprime u.re u.im) (ha : a ∣ u) :
    IsCoprime a.re a.im := by
  obtain ⟨b, rfl⟩ := ha
  obtain ⟨r, s, he⟩ := h
  refine ⟨r * b.re + s * b.im, -r * b.im + s * (b.re - b.im), ?_⟩
  rw [re_mul, im_mul] at he
  linarith only [he]

/-- Recover an Eisenstein k-th power from the rational norm when the
trace is coprime to the desired root. No squarefree assumption on m. -/
theorem power_factor {u : IntRing} {m w k : ℕ} (hk : k ≠ 0)
    (hn : u.norm = (m : ℤ) * (w : ℤ) ^ k)
    (hc : IsRelPrime (w : IntRing) (u + star u)) (hw : w ≠ 0) :
    ∃ α β : IntRing, u = α * β ^ k ∧ α.norm = m ∧ β.norm = w := by
  have hpow : (w : IntRing) ^ k ∣ u * star u := by
    rw [← norm_mul_star, hn, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    exact dvd_mul_left _ _
  obtain ⟨a, b, ha, hb, hab⟩ := exists_dvd_and_dvd_of_dvd_mul
    ((dvd_pow_self _ hk).trans hpow)
  have hwa : a ∣ (w : IntRing) := ⟨_, hab⟩
  have hwb : b ∣ (w : IntRing) := ⟨a, hab.trans (mul_comm _ _)⟩
  have hca : IsRelPrime a (star u) := fun _ hd he =>
    hc (hd.trans hwa) (dvd_add (hd.trans ha) he)
  have hcb : IsRelPrime b u := fun _ hd he =>
    hc (hd.trans hwb) (dvd_add he (hd.trans hb))
  have hs {A B : IntRing} (h : A ∣ B) : star A ∣ star B := by
    obtain ⟨C, h⟩ := h
    exact ⟨star C, by rw [h, star_mul, mul_comm]⟩
  have hsa : star a ∣ star u := hs ha
  have hsb : star b ∣ u := by simpa using hs hb
  have hstar : (w : IntRing) = star a * star b := by
    simpa [star_mul, mul_comm] using congrArg star hab
  have h₁ : star a ∣ b :=
    (hca.of_dvd_right hsa).symm.dvd_of_dvd_mul_left (hab ▸ (show star a ∣ (w : IntRing)
      from ⟨_, hstar⟩))
  have h₂ : b ∣ star a := (hcb.of_dvd_right hsb).dvd_of_dvd_mul_right (hstar ▸ hwb)
  have hne := norm_of_associated (associated_of_dvd_dvd h₂ h₁)
  rw [norm_star] at hne
  have hsq := congrArg QuadraticAlgebra.norm hab
  rw [norm_natCast, map_mul, hne] at hsq
  have heq : a.norm = w := by
    have hw' : (0 : ℤ) < w := by exact_mod_cast Nat.pos_of_ne_zero hw
    nlinarith only [hsq, norm_nonneg a, hw']
  obtain ⟨α, hα⟩ := hca.pow_left.dvd_of_dvd_mul_right ((pow_dvd_pow_of_dvd hwa k).trans hpow)
  refine ⟨α, a, hα.trans (mul_comm _ _), ?_, heq⟩
  rw [hα, map_mul, map_pow, heq, mul_comm] at hn
  exact mul_right_cancel₀ (pow_ne_zero _ (by exact_mod_cast hw : (w : ℤ) ≠ 0)) hn

#print axioms norm_formula
#print axioms coord_bound
#print axioms norm_nonneg
#print axioms norm_pos
#print axioms norm_abs
#print axioms norm_mul_star
#print axioms balanced_square
#print axioms quotient_identity
#print axioms remainder_strict
#print axioms unit_iff
#print axioms norm_of_associated
#print axioms six_iff
#print axioms rotate
#print axioms primitive_factor
#print axioms power_factor
end Eisenstein

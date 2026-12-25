import CondensedAnalytic.LiquidTheory.BestTerms

/-! Weak and strong polynomial envelopes with a strict exponent gap.
These statements include the quasi-Banach range, without taking any norm
on the space of coefficients. -/
noncomputable section
open Finset
namespace CondensedAnalytic.LiquidTheory.Spectrum
variable {ι κ : Type*} {x : ι → ℝ} {y : κ → ℝ} {q : ℕ → ℝ} {b : ℝ} {n : ℕ}
variable {p r C a : ℝ}

def Moment (x : ι → ℝ) (p : ℝ) := Summable fun i => x i ^ p

def Liquid (x : ι → ℝ) (a : ℝ) := ∃ p, 0 < p ∧ p < a ∧ Moment x p

def poly (C p : ℝ) (n : ℕ) := C / (n + 1 : ℝ) ^ p⁻¹

lemma poly_nonneg (hC : 0 ≤ C) (p : ℝ) (n : ℕ) : 0 ≤ poly C p n := by
  unfold poly
  positivity

lemma Dominated.rpow (h : Dominated x q) (hx : ∀ i, 0 ≤ x i)
    (p : ℝ) (hp : 0 ≤ p) :
    Dominated (fun i => x i ^ p) (fun n => q n ^ p) := by
  intro n s hs
  apply h n
  intro i hi
  exact lt_of_not_ge fun hg => (hs i hi).not_ge (Real.rpow_le_rpow (hx i) hg hp)

lemma poly_rpow (hC : 0 ≤ C) (hp : 0 < p) (n : ℕ) :
    poly (C ^ p⁻¹) p n ^ p = C / (n + 1 : ℝ) := by
  unfold poly
  rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_inv_rpow hC hp.ne',
    Real.rpow_inv_rpow (by positivity) hp.ne']

theorem Moment.weak (h : Moment x p) (hx : ∀ i, 0 ≤ x i) (hp : 0 < p) :
    Dominated x (poly ((∑' i, x i ^ p) ^ p⁻¹) p) := by
  let M := ∑' i, x i ^ p
  have hM : 0 ≤ M := tsum_nonneg fun i => Real.rpow_nonneg (hx i) _
  intro n s hs
  by_contra! hc
  have hl : (n+1 : ℝ) ≤ s.card := by exact_mod_cast hc
  have hpos : 0 < (n+1 : ℝ) := by positivity
  have hs' : M ≤ ∑ _i ∈ s, M / (n+1 : ℝ) := by
    rw [sum_const, nsmul_eq_mul]
    exact (le_of_eq (mul_div_cancel₀ M hpos.ne').symm).trans
      (mul_le_mul_of_nonneg_right hl (div_nonneg hM hpos.le))
  apply (lt_irrefl M)
  refine (hs'.trans_lt (sum_lt_sum_of_nonempty (card_pos.mp (Nat.zero_le n |>.trans_lt hc))
    (g := fun i => x i ^ p) ?_)).trans_le ?_
  · intro i hi
    rw [← poly_rpow hM hp n]
    exact Real.rpow_lt_rpow (poly_nonneg (by positivity) _ _) (hs i hi) hp
  · exact Summable.sum_le_tsum s (fun i _ => Real.rpow_nonneg (hx i) _) h

theorem poly_moment (hC : 0 ≤ C) (hp : 0 < p) (hpr : p < r) :
    Moment (poly C p) r := by
  have e : 1 < p⁻¹ * r := by rwa [inv_mul_eq_div, one_lt_div hp]
  have hs := ((Real.summable_one_div_nat_add_rpow 1 _).mpr e).mul_left (C ^ r)
  refine hs.congr ?_
  intro n
  dsimp only [poly]
  rw [abs_of_pos (by positivity : 0 < (n : ℝ) + 1), Real.div_rpow hC (by positivity),
    Real.rpow_mul (by positivity : 0 ≤ (n : ℝ) + 1), mul_one_div]

theorem Dominated.moment (h : Dominated x q) (hx : ∀ i, 0 ≤ x i) (hn : ∀ n, 0 ≤ q n)
    (hp : 0 ≤ p) (hs : Moment q p) :
    Moment x p ∧ ∑' i, x i ^ p ≤ ∑' n, q n ^ p :=
  summable_transfer (h.rpow hx p hp) (fun i => Real.rpow_nonneg (hx i) _) hs
    (fun n => Real.rpow_nonneg (hn n) _)

theorem liquid_iff (hx : ∀ i, 0 ≤ x i) :
    Liquid x a ↔ ∃ p C, 0 < p ∧ p < a ∧ 0 ≤ C ∧ Dominated x (poly C p) := by
  constructor
  · rintro ⟨p,hp,ha,h⟩
    exact ⟨p,_,hp,ha,Real.rpow_nonneg (tsum_nonneg fun i => Real.rpow_nonneg (hx i) _) _,
      h.weak hx hp⟩
  · rintro ⟨p,C,hp,ha,hC,h⟩
    obtain ⟨r,hr,hr'⟩ := exists_between ha
    exact ⟨r,hp.trans hr,hr',(h.moment hx (poly_nonneg hC _) (hp.trans hr).le
      (poly_moment hC hp hr)).1⟩

theorem poly_moment_iff (hp : 0 < p) (r : ℝ) :
    Moment (poly 1 p) r ↔ p < r := by
  have he : (fun n => poly 1 p n ^ r) =
      (fun n : ℕ => 1 / |(n : ℝ) + 1| ^ (p⁻¹ * r)) := by
    ext n
    rw [abs_of_pos (by positivity), Real.rpow_mul (by positivity),
      poly, Real.div_rpow zero_le_one (by positivity), Real.one_rpow]
  rw [Moment, he, Real.summable_one_div_nat_add_rpow, inv_mul_eq_div, one_lt_div hp]

theorem liquid_poly_iff (hp : 0 < p) :
    Liquid (poly 1 p) a ↔ p < a := by
  constructor
  · rintro ⟨r,_,ha,hs⟩
    exact ((poly_moment_iff hp r).mp hs).trans ha
  · intro ha
    obtain ⟨r,hl,hu⟩ := exists_between ha
    exact ⟨r,hp.trans hl,hu,(poly_moment_iff hp r).mpr hl⟩

end CondensedAnalytic.LiquidTheory.Spectrum

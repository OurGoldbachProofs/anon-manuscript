module

public import GRHDeepExtSuite
public import GRHApex.FundamentalClassNumber
public import GRHApex.PrimeGenerators
public import GRHApex.GoldbachShortAsymptotic
public import GRHApex.TernaryTight

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApex
noncomputable section
open GRHPillars NumberField GRHDeep.Binary Filter
open scoped Topology Classical

/-- Ankeny for the character supplied by the zeta factorization.
The resulting rational prime has no degree-one prime above it. -/
theorem prime_without_ideal (hg : PrimitiveGRH) (K : Type*) [Field K] [NumberField K]
    [IsTotallyComplex K] (h : Module.finrank ℚ K = 2) :
    ∃ p : ℕ, p.Prime ∧ GRHDeep.primeSymbol (discr K) p = -1 ∧
      (∀ I : Ideal (𝓞 K), Ideal.absNorm I ≠ p) ∧
      (p:ℝ) ≤ 2 * 10^36 * Real.log (3 * ((discr K).natAbs:ℝ))^2 := by
  let d := (discr K).natAbs
  have hd : discr K = -(d:ℤ) := IQ.negative_discr K h
  have h2 := (IQ.discr_size K h hd).1
  let : NeZero d := ⟨by omega⟩
  obtain ⟨χ,hχ,hc,_,_⟩ := imaginary_quadratic_zeta K h hd
  obtain ⟨p,hp,h0,h1,hb⟩ := ankeny hg d h2 χ hχ
  rw [hc p hp, ← hd] at h0 h1
  have ht : GRHDeep.primeSymbol (discr K) p = 0 ∨ GRHDeep.primeSymbol (discr K) p = 1 ∨
      GRHDeep.primeSymbol (discr K) p = -1 := by
    unfold GRHDeep.primeSymbol
    split
    · exact ZMod.isQuadratic_χ₈ (discr K)
    · exact jacobiSym.trichotomy (discr K) p
  have he : GRHDeep.primeSymbol (discr K) p = -1 := by
    rcases ht with ht|ht|ht
    · exact (h0 (by simp [ht])).elim
    · exact (h1 (by simp [ht])).elim
    · exact ht
  refine ⟨p,hp,he,?_,hb⟩
  intro I hI
  have hz := prime_ideal_count K h p hp
  rw [he,Int.cast_neg,Int.cast_one,add_neg_cancel,Nat.cast_eq_zero] at hz
  change (IQ.ideals K p).ncard = 0 at hz
  have hfin := IQ.finite_ideals K p
  have hn : (IQ.ideals K p).Nonempty := ⟨I,hI⟩
  exact (Set.ncard_pos hfin |>.mpr hn).ne' hz

/-- A decreasing tolerance witnessing the relative asymptotic. -/
def tolerance (X : ℕ) : ℝ := 32 / Real.sqrt (Real.sqrt (Real.log X))

theorem tolerance_zero : Tendsto tolerance atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))

theorem shrinking_exceptions (hg : PrimitiveGRH) (X : ℕ) (hx : 256 ≤ X)
    (hl : 32^4 ≤ Real.log X) :
    ((pairExceptions X (tolerance X)).card:ℝ) ≤ 2049 * 10^59 * scale 4 X := by
  let L := Real.log (X:ℝ)
  let R := Real.sqrt (Real.sqrt L)
  have hx' : (256:ℝ) ≤ X := by exact_mod_cast hx
  have hL : 1 ≤ L := by unfold L; linarith only [hl]
  have hr : 32 ≤ R := by
    unfold R
    rw [Real.le_sqrt (by norm_num) (by positivity),Real.le_sqrt (by norm_num) (by positivity)]
    exact le_trans (by norm_num : ((32:ℝ)^2)^2 ≤ 32^4) hl
  have hr0 : 0 < R := by linarith
  have hr2 : R^2 = Real.sqrt L := Real.sq_sqrt (by positivity)
  have he : 0 < tolerance X := show 0 < 32/R by positivity
  have he1 : tolerance X ≤ 1 := (div_le_one hr0).mpr hr
  have hlog : L ≤ Real.log (3*(X:ℝ)) := Real.log_le_log (by positivity) (by linarith)
  have hcut : 2 * logCutoff (tolerance X) ≤ L := by
    rw [logCutoff,min_eq_left (by linarith : tolerance X / 8 ≤ 1 / 8)]
    change 2 * (54 / (32 / R / 8)^4) ≤ L
    have h4 : R^4 = L := by rw [show R^4 = (R^2)^2 by ring,hr2,Real.sq_sqrt (by linarith)]
    field_simp
    linarith only [h4,hL]
  have hR : R^2 ≤ Real.log (3*(X:ℝ)) := by
    rw [hr2]
    exact (Real.sqrt_le_iff.mpr ⟨by linarith,le_self_pow₀ hL (by decide)⟩).trans hlog
  refine (goldbach_exceptions hg he X hx (he1.trans (hL.trans hlog)) hcut).trans ?_
  have hc : 2049 * 10^59 / tolerance X^2 ≤ 2049 * 10^59 * Real.log (3*(X:ℝ)) := by
    change 2049 * 10^59 / (32 / R)^2 ≤ _
    rw [div_pow,div_div_eq_mul_div]
    linarith only [hR,sq_nonneg R]
  exact (mul_le_mul_of_nonneg_right hc (by have := hL.trans hlog; positivity :
    0 ≤ Real.sqrt X * Real.log (3 * (X:ℝ))^3)).trans_eq (by unfold scale; ring)

/-- On a density-one set of the even targets in [1,X], the relative
error of the ordinary count is at most a quantity tending to zero. -/
theorem unweighted_goldbach (hg : PrimitiveGRH) :
    Tendsto tolerance atTop (𝓝 0) ∧
    Tendsto (fun X : ℕ => ((pairExceptions X (tolerance X)).card:ℝ) / (evenPrefix X).card)
      atTop (𝓝 0) := by
  refine ⟨tolerance_zero,?_⟩
  let C : ℝ := 2049 * 10^59
  have ht := ((scale_ratio 4).comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (4*C)
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ ht
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 256,hlog.eventually (eventually_ge_atTop (32^4))]
    with X hx hL
  have hl := even_prefix_lower (show 4 ≤ X by omega)
  have hp : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  calc
    _ ≤ ((pairExceptions X (tolerance X)).card:ℝ) / ((X:ℝ)/4) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ ≤ C * scale 4 X / ((X:ℝ)/4) :=
      div_le_div_of_nonneg_right (shrinking_exceptions hg X hx hL) (by positivity)
    _ = _ := by simp only [Function.comp_apply]; ring

end
end GRHApex

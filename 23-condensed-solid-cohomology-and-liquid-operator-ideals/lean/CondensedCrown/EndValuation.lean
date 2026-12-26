import CondensedCrown.EndScalars

/-! Divisibility and unit tests using the finite residues of each cell. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCondensed.Light LiquidNullSequence CondensedAnalytic.LiquidTheory
open CondensedDeep CondensedDeepExt CondensedFrontier
open CondensedApex.Corona CondensedZenith.Endomorphism
namespace CondensedCrown.Corona
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
attribute [local instance] copies_limits copies_colimits power_add onto_epi
variable {p : ℕ}


open CondensedDeepExt.Crt

lemma digit_mono {k n : ℕ} (h : k ≤ n) {x : Scalar p} (hx : digit p n x = 0) :
    digit p k x = 0 := by
  rw [digit_spec] at hx ⊢
  rw [← red_residue _ h,hx,map_zero]

lemma digit_zero (x : Scalar p) : digit p 0 x = 0 :=
  (ZMod.subsingleton_iff.mpr (show place (fixedBase p) 0 = 1 from rfl)).elim _ _

variable [Fact p.Prime]

theorem digit_divides (k : ℕ) (x : Scalar p) :
    digit p k x = 0 ↔ (p : ℤ_[p]) ^ k ∣ scalars p x := by
  rw [← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow,RingHom.mem_ker]
  change digit p k x = 0 ↔ PadicInt.toZModPow k (scalarPadic p x) = 0
  rw [scalarPadic_mod]
  constructor
  · intro h
    rw [finiteScalar,RingHom.comp_apply,h,map_zero]
  intro h
  rw [← recover_digit,h,map_zero]

theorem digit_factor (k : ℕ) {x : Scalar p} (hx : digit p k x = 0) :
    ∃ y : Scalar p, x = (p : Scalar p)^k * y := by
  obtain ⟨z,hz⟩ := (digit_divides k x).mp hx
  obtain ⟨y,rfl⟩ := (scalars p).surjective z
  refine ⟨y,(scalars p).injective ?_⟩
  rw [map_mul,map_pow,map_natCast,hz]

lemma digit_scale (k n : ℕ) (x : Scalar p) :
    digit p (k+n) ((p : Scalar p)^k * x) = 0 ↔ digit p n x = 0 := by
  rw [digit_divides,digit_divides,map_mul,map_pow,map_natCast,pow_add]
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact mul_dvd_mul_iff_left (pow_ne_zero _ hp)

lemma digit_unit {x : Scalar p} (h : digit p 1 x ≠ 0) : IsUnit x := by
  have hu : IsUnit (scalars p x) := by
    by_contra hh
    apply h
    rw [digit_divides,pow_one,← PadicInt.norm_lt_one_iff_dvd]
    exact PadicInt.not_isUnit_iff.mp hh
  exact ((scalars p).symm_apply_apply x) ▸ hu.map (scalars p).symm

end CondensedCrown.Corona

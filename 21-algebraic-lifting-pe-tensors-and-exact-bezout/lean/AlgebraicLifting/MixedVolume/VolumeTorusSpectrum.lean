import AlgebraicLifting.Core.CosetBounds

/-! # Mixed-volume budgets for translated power maps

The exponent matrix need not be invertible. The same uniform bound
over translates controls both the original point count and the
spectrum on the quotient by the image.
-/

noncomputable section
namespace AlgebraicLifting.MixedVolume
open AlgebraicLifting.Core AlgebraicLifting.Core.Spectrum Finset
open scoped Classical
variable {ι K S : Type} [Field K] [Fintype ι]

def pullPowerHom (K : Type) [Field K] (U : ι → ι → ℕ) : (ι → Kˣ) →* (ι → Kˣ) where
  toFun := pullPower U
  map_one' := by ext; simp [pullPower]
  map_mul' x y := by
    funext i
    simp only [pullPower, Pi.mul_apply, mul_pow, prod_mul_distrib]

variable [DecidableEq ι] [Fintype K] [DecidableEq K] [Fintype S]

/-- Both the geometric budget and the sharper multiple of the kernel
size are recorded. The deficit is taken at the sharper budget. -/
structure TorusEstimate (x : S → ι → Kˣ) (U : ι → ι → ℕ) (D : ℝ) : Prop where
  bound : (Fintype.card S : ℝ) ≤ D
  translates : TranslateBounds x (pullPower U) ⌊D⌋₊
  rounded : Fintype.card S ≤
    Nat.card (pullPowerHom K U).ker * (⌊D⌋₊ / Nat.card (pullPowerHom K U).ker)
  character : ∀ χ : AddChar (Labels (pullPowerHom K U)) ℂ, χ ≠ 0 →
    ‖∑ s, χ (label (pullPowerHom K U) (x s))‖ ≤
      (loss (pullPowerHom K U) ⌊D⌋₊ (Fintype.card S) : ℝ)
  parseval : (∑ χ ∈ univ.erase (0 : AddChar (Labels (pullPowerHom K U)) ℂ),
      ‖∑ s, χ (label (pullPowerHom K U) (x s))‖ ^ 2) =
    (Nat.card (pullPowerHom K U).ker : ℝ) *
      (∑ a, (load (label (pullPowerHom K U) ∘ x) a : ℝ) ^ 2) - (Fintype.card S : ℝ) ^ 2
  energy_le : energy (load (label (pullPowerHom K U) ∘ x)) ≤
    (Fintype.card S : ℝ) * loss (pullPowerHom K U) ⌊D⌋₊ (Fintype.card S)

theorem torusEstimate_of_hits (x : S → ι → Kˣ) (U : ι → ι → ℕ) (D : ℝ)
    (h : ∀ z, (hits x (pullPower U) z : ℝ) ≤ D) : TorusEstimate x U D := by
  let T := pullPowerHom K U
  have cap : ∀ z, hits x T z ≤ ⌊D⌋₊ := fun z => Nat.le_floor (h z)
  have tr := translateAverage x T ⌊D⌋₊ cap
  obtain ⟨hχ, hP, hE⟩ := spectralBounds T x cap
  refine ⟨(Nat.cast_le.mpr tr.bound).trans (Nat.floor_le
    ((Nat.cast_nonneg _).trans (h 1))), tr, ?_, hχ, hP, hE⟩
  have hh := sum_le_sum (s := univ) (fun a _ => cosetCap T x cap a)
  rw [load_sum, sum_const, card_univ, label_card, smul_eq_mul] at hh
  exact hh

end AlgebraicLifting.MixedVolume

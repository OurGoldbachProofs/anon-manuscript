module

public import EffectiveMordellLangAndChabauty.MordellLangInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellLangAndChabauty
noncomputable section

open Module

variable {r g w d : ℕ} {L E : ℂ → ℂ}

/-- The arithmetic rank equals the analytic order at one, using the
nonvanishing analytic factor on the given neighborhood. -/
theorem centralOrder (h : StrongBSD r L E) : analyticOrderAt L 1 = r := by
  obtain ⟨hu, hne⟩ := h.hol 1 (Or.inr (by simpa using h.pos))
  have heq : L =ᶠ[nhds (1 : ℂ)] ((fun s : ℂ ↦ s - 1) ^ r) * h.unit := h.germ
  have hm : AnalyticAt ℂ ((fun s : ℂ ↦ s - 1) ^ r) 1 :=
    (analyticAt_id.sub analyticAt_const).pow r
  rw [analyticOrderAt_congr heq, analyticOrderAt_mul hm hu, analyticOrderAt_centeredMonomial,
    hu.analyticOrderAt_eq_zero.mpr hne, add_zero]

theorem rankBelowGenus (h : StrongBSD r L E) (hlt : analyticOrderAt L 1 < g) : r < g := by
  rw [centralOrder h] at hlt
  exact ENat.natCast_lt_natCast.mp hlt

/-- Distinct orders of products. The two translated sets meet only
at the sum of the last order on the left and the first on the right. -/
theorem productOrders {A B C : Finset ℕ} (ha : A.Nonempty) (hb : B.Nonempty)
    (h : ∀ i ∈ A, ∀ j ∈ B, i + j ∈ C) : A.card + B.card ≤ C.card + 1 := by
  let a := A.max' ha
  let b := B.min' hb
  let U := A.image (fun i ↦ i + b)
  let V := B.image (fun j ↦ a + j)
  have hu : U.card = A.card := Finset.card_image_of_injective A (add_left_injective b)
  have hv : V.card = B.card := Finset.card_image_of_injective B (add_right_injective a)
  have hun : U ∪ V ⊆ C := by
    intro n hn
    rcases Finset.mem_union.mp hn with hu' | hv'
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu'
      exact h i hi b (B.min'_mem hb)
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv'
      exact h a (A.max'_mem ha) j hj
  have hint : U ∩ V ⊆ {a + b} := by
    intro n hn
    obtain ⟨hu', hv'⟩ := Finset.mem_inter.mp hn
    obtain ⟨i, hi, h₁⟩ := Finset.mem_image.mp hu'
    obtain ⟨j, hj, h₂⟩ := Finset.mem_image.mp hv'
    have hia : i ≤ a := A.le_max' i hi
    have hbj : b ≤ j := B.min'_le j hj
    rw [Finset.mem_singleton]
    omega
  rw [← hu, ← hv, ← Finset.card_union_add_card_inter]
  exact Nat.add_le_add (Finset.card_le_card hun)
    ((Finset.card_le_card hint).trans_eq (Finset.card_singleton _))

/-- The residual series contains the w-dimensional reduced system.
The product inequality and Riemann–Roch give the Clifford estimate. -/
theorem fixedDivisorDegree (data : CanonicalSeries g d w) (hw : 0 < w) :
    d + 2 * w ≤ 2 * g := by
  have hn := Finset.card_pos.mp (hw.trans_le data.subsystem)
  have h := productOrders data.constants hn data.product
  rw [data.genus] at h
  have rr := data.riemannRoch
  have hs := data.subsystem
  omega

variable {p : ℕ} [Fact p.Prime]

theorem annihilatorDimension (A : LogConditions p g r w) : g ≤ r + w := by
  have h := A.equations.finrank_range_add_finrank_ker
  have hr := A.equations.range.finrank_le
  rw [A.reduction, finrank_pi, Fintype.card_fin] at h
  rw [finrank_pi, Fintype.card_fin] at hr
  omega

theorem stollDegree (A : LogConditions p g r w) (hr : r < g)
    (data : CanonicalSeries g d w) : d ≤ 2 * r := by
  have h := annihilatorDimension A
  have hd := fixedDivisorDegree data (by omega)
  omega

/-- Full dimension of the span of logarithms forces the annihilating
differential to be zero. The algebraic rank alone would not imply this. -/
theorem fullLogSpan (S : Set (Fin g → ℚ_[p]))
    (hS : finrank ℚ_[p] (Submodule.span ℚ_[p] S) = g)
    (ω : (Fin g → ℚ_[p]) →ₗ[ℚ_[p]] ℚ_[p]) (hω : ∀ x ∈ S, ω x = 0) : ω = 0 := by
  have htop : Submodule.span ℚ_[p] S = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hS, finrank_pi, Fintype.card_fin])
  have hle : Submodule.span ℚ_[p] S ≤ ω.ker :=
    Submodule.span_le.mpr fun x hx ↦ LinearMap.mem_ker.mpr (hω x hx)
  rw [htop] at hle
  exact LinearMap.ker_eq_top.mp (top_unique hle)

/-- The logarithm matrices of the standard basis in dimensions one and two. -/
theorem fullLogMatrices (p : ℕ) [Fact p.Prime] :
    (∀ u : Fin 1 → ℚ_[p], (1 : Matrix (Fin 1) (Fin 1) ℚ_[p]).mulVec u = 0 → u = 0) ∧
    (∀ u : Fin 2 → ℚ_[p], (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]).mulVec u = 0 → u = 0) := by
  simp

#print axioms centralOrder
#print axioms rankBelowGenus
#print axioms productOrders
#print axioms fixedDivisorDegree
#print axioms annihilatorDimension
#print axioms stollDegree
#print axioms fullLogSpan
#print axioms fullLogMatrices

end
end EffectiveMordellLangAndChabauty

import AlgebraicLifting.Projective.FacetCompletion
import AlgebraicLifting.Intersection.FaceMin

/-! # Every face of a dilated simplex is a coordinate stratum -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Projective

open MvPolynomial MixedVolume

namespace Facet
open Intersection Finset
open scoped Pointwise

variable {ι K : Type} [Field K] [Fintype ι]

def weight (w : ι → ℤ) : Unit ⊕ ι → ℤ := Sum.elim (fun _ => 0) w

def IsMinimum (w : ι → ℤ) (b : ℤ) : Prop :=
  (∀ k, b ≤ weight w k) ∧ ∃ k, weight w k = b

theorem minimum_exists (w : ι → ℤ) : ∃ b, IsMinimum w b := by
  obtain ⟨k,_,h⟩ := univ.exists_min_image (weight w) univ_nonempty
  exact ⟨_,fun i => h i (mem_univ _),k,rfl⟩

variable {w : ι → ℤ} {b : ℤ} {d : ℕ}

theorem order_gap {e : ι →₀ ℕ} (he : ∑ i, e i ≤ d) (w : ι → ℤ) (b : ℤ) :
    ∑ k, (weight w k - b) * (completeExponent d e k : ℤ) =
      orderAt w e - b * d := by
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, total_exponent he]
  rw [Fintype.sum_sum_type, Fintype.sum_unique]
  simp [weight, exponent_right, orderAt]

theorem order_lower (hb : IsMinimum w b) (u : ι → ℕ) (hu : ∑ i, u i ≤ d) :
    b * d ≤ orderAt w u := by
  let e := Finsupp.equivFunOnFinite.symm u
  have he : ∑ i, e i ≤ d := hu
  change b * d ≤ orderAt w e
  rw [← sub_nonneg, ← order_gap he]
  exact sum_nonneg fun k _ => mul_nonneg (sub_nonneg.mpr (hb.1 k)) (Int.natCast_nonneg _)

variable [DecidableEq ι] {P : MixedVolume.Poly ι}

theorem minimum_vertex (hP : P.body = (d : ℝ) • unitSimplex ι) (hb : IsMinimum w b) :
    ∃ u : ι → ℕ, embed u ∈ P.body ∧ orderAt w u = b * d := by
  obtain ⟨j,hj⟩ := hb.2
  cases j with
  | inl j =>
    refine ⟨0,(simplex_membership hP _).mpr (by simp),?_⟩
    change 0 = b at hj
    simp [orderAt, ← hj]
  | inr i =>
    refine ⟨Pi.single i d,(simplex_membership hP _).mpr ?_,?_⟩
    · simp [Pi.single_apply]
    change w i = b at hj
    simp [orderAt, Pi.single_apply, hj, mul_ite]

theorem simplex_face (hP : P.body = (d : ℝ) • unitSimplex ι)
    (hb : IsMinimum w b) {e : ι →₀ ℕ} (he : embed e ∈ P.body) :
    embed e ∈ lowerFace P w ↔ ∀ k, completeExponent d e k ≠ 0 → weight w k = b := by
  have hs := (simplex_membership hP e).mp he
  have hmin : embed e ∈ lowerFace P w ↔ orderAt w e = b * d := by
    constructor
    · intro hm
      obtain ⟨u,hu,hu'⟩ := minimum_vertex hP hb
      have hle := hm.2 _ hu
      rw [heightAt_embed, heightAt_embed,hu'] at hle
      exact le_antisymm (Int.cast_le.mp hle) (order_lower hb _ hs)
    intro he'
    obtain ⟨t,⟨u,hu,hut⟩,h⟩ := bottom_poly w P
    refine ⟨he,fun z hz => le_trans ?_ (h z hz)⟩
    rw [← hut, heightAt_embed, heightAt_embed, he']
    exact Int.cast_le.mpr (order_lower hb _ ((simplex_membership hP _).mp hu))
  rw [hmin, ← sub_eq_zero, ← order_gap hs,
    sum_eq_zero_iff_of_nonneg (fun k _ =>
      mul_nonneg (sub_nonneg.mpr (hb.1 k)) (Int.natCast_nonneg _))]
  constructor
  · intro h k hk
    exact sub_eq_zero.mp ((mul_eq_zero.mp (h k (mem_univ _))).resolve_right
      (by exact_mod_cast hk))
  intro h k _
  by_cases hk : completeExponent d e k = 0
  · simp [hk]
  rw [h k hk, sub_self, zero_mul]

end Facet

end AlgebraicLifting.Projective

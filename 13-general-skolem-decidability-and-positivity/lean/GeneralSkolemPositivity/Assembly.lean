import GeneralSkolemPositivity.Algebra
import GeneralSkolemPositivity.Lattice

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GeneralSkolemPositivity

open Finset

/-- For each place use maximizing generators. The factors s have total
logarithm zero. No additive constant occurs in the resulting height bound. -/
theorem adapted_height {W : Type*} [Fintype W] {a : ℕ}
    (u : W → Fin a → ℝ) (V s Y : W → ℝ) (σ : Equiv.Perm (Fin a)) (last : Fin a)
    (hu : ∀ w i, 0 < u w i) (hs : ∀ w, 0 < s w) (hy : ∀ w, 0 < Y w)
    (selected : ∀ w i, ((∏ j ∈ univ.erase i, u w j) * u w (σ i)) *
      (if i = last then s w * Y w else 1) ≤ V w)
    (formula : ∑ w, Real.log (s w) = 0) :
    ∑ w, Real.log (Y w) ≤ a * ((∑ w, Real.log (V w)) -
      ∑ w, Real.log (∏ i, u w i)) := by
  refine zero_comparison a _ _ _ _ ?_ formula
  intro w
  have hp : 0 < ∏ i, u w i := prod_pos fun i _ => hu w i
  have bound : (∏ i, u w i) ^ a * s w * Y w ≤ V w ^ a := by
    rw [← adapted_cycle (u w) σ last]
    have h := prod_le_prod₀ (s := univ) (fun i _ => ?_) (fun i _ => selected w i)
    · simpa using h
    · exact mul_nonneg (mul_nonneg (prod_nonneg fun j _ => (hu w j).le) (hu w _).le)
        (by split; exacts [(mul_pos (hs w) (hy w)).le, zero_le_one])
  have hlog := Real.log_le_log (mul_pos (mul_pos (pow_pos hp a) (hs w)) (hy w)) bound
  rw [Real.log_mul (mul_pos (pow_pos hp a) (hs w)).ne' (hy w).ne',
    Real.log_mul (pow_pos hp a).ne' (hs w).ne', Real.log_pow, Real.log_pow] at hlog
  exact hlog

/-- A bounded representative really gives the same full sum test, including
all simultaneous block cancellations. -/
theorem bounded_representative {I G : Type*} {K : Type} [Field K] [AddCommGroup G]
    {χ : Characters I G K} {c : I → K} {B : Finset (Finset I)}
    {H : UniformHeight I K} (D : UnitData χ c B H) (hc : ∀ i, c i ≠ 0)
    {s : Finset I} (part : Partitions s B)
    (x : G) (hm : ∀ t ∈ B, MinimalZero (exponential χ c x) t) :
    ∃ (tag : Fin D.period) (z : Fin D.dim → ℤ), (∀ j, |z j| ≤ boxRadius D) ∧
      x - D.lift tag z ∈ relation χ B ∧ ∑ i ∈ s, exponential χ c (D.lift tag z) i = 0 := by
  refine ⟨D.tag x, D.free x, quotient_box D hc x hm, D.reduce x, ?_⟩
  have hv := (relation χ B).neg_mem (D.reduce x)
  rw [neg_sub] at hv
  simpa using translate_zero part hm hv

theorem product_zero_set {I : Type*} [Fintype I] {K : Type} [Field K] {r : ℕ}
    (a : I → Fin r → Kˣ) (c : I → K) (hc : ∀ i, c i ≠ 0)
    (H : UniformHeight I K)
    (data : ∀ B : Finset (Finset I), UnitData (productCharacters a) c B H) :
    ∃ F : Set (Set (Fin r → ℤ)), F.Finite ∧
      (∀ C ∈ F, ∃ B x, C = affineClass (relation (productCharacters a) B) x) ∧
      ∀ x : Fin r → ℤ, (∑ i, c i * ∏ j, ((a i j ^ x j : Kˣ) : K)) = 0 ↔
        ∃ C ∈ F, x ∈ C :=
  pure_zero_union (productCharacters a) c hc H data

#print axioms adapted_height
#print axioms bounded_representative
#print axioms product_zero_set

end GeneralSkolemPositivity

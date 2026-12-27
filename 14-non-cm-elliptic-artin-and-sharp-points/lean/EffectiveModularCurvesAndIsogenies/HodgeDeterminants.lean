module
public import EffectiveModularCurvesAndIsogenies.IsogenyClassSizes

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveModularCurvesAndIsogenies
open NumberField Real
open scoped NumberField
variable {K : Type*} [Field K] [NumberField K]

/-- An integral section of a metrized line. I is its zero ideal and r its
    squared norms at every embedding, with both complex embeddings counted. -/
noncomputable def sectionHeight (I : Ideal (𝓞 K)) (r : (K →ₐ[ℚ] ℂ) → ℝ) :=
  (log (Ideal.absNorm I) - (∑ σ, log (r σ))/2) / (Module.finrank ℚ K : ℝ)

theorem hodge_pullback (I J : Ideal (𝓞 K)) (r : (K →ₐ[ℚ] ℂ) → ℝ)
    (hi : 0 < Ideal.absNorm I) (hj : 0 < Ideal.absNorm J)
    (hr : ∀ σ, 0 < r σ) {n : ℕ} (hn : 0 < n) :
    Module.finrank ℚ K * (sectionHeight I r - sectionHeight (I*J) (fun σ => n * r σ)) =
    Module.finrank ℚ K * log n / 2 - log (Ideal.absNorm J) := by
  have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K)).ne'
  have hl : ∑ σ, log (n * r σ) =
      Module.finrank ℚ K * log n + ∑ σ, log (r σ) := by
    simp_rw [fun σ => log_mul (by positivity : (n:ℝ) ≠ 0) (hr σ).ne']
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    simp
  unfold sectionHeight
  rw [map_mul, Nat.cast_mul, log_mul (by positivity) (by positivity), hl]
  field_simp
  ring

theorem principal_composition {n : ℕ} (J J' : Ideal (𝓞 K))
    (hj : 0 < Ideal.absNorm J) (hj' : 0 < Ideal.absNorm J')
    (comp : J*J' = Ideal.span {(n : 𝓞 K)}) :
    log (Ideal.absNorm J) + log (Ideal.absNorm J') = Module.finrank ℚ K * log n := by
  rw [← log_mul (by positivity) (by positivity), ← Nat.cast_mul, ← map_mul, comp,
    Ideal.absNorm_span_natCast, RingOfIntegers.rank, Nat.cast_pow, log_pow]

theorem elliptic_hodge_bound (I J J' : Ideal (𝓞 K)) (r : (K →ₐ[ℚ] ℂ) → ℝ)
    (hi : 0 < Ideal.absNorm I) (hj : 0 < Ideal.absNorm J) (hj' : 0 < Ideal.absNorm J')
    (hr : ∀ σ, 0 < r σ) {n : ℕ} (hn : 0 < n)
    (comp : J*J' = Ideal.span {(n : 𝓞 K)}) :
    |sectionHeight I r - sectionHeight (I*J) (fun σ => n*r σ)| ≤ log n / 2 :=
  elliptic_dual_lengths (Module.finrank_pos) hn (log_natCast_nonneg _) (log_natCast_nonneg _)
    (principal_composition J J' hj hj' comp) (hodge_pullback I J r hi hj hr hn)

/-- Use the actual dual map between dual varieties, of the same degree.
    The equalities identify the heights of the varieties with their duals. -/
theorem dual_hodge_bound (I J I' J' : Ideal (𝓞 K)) (r r' : (K →ₐ[ℚ] ℂ) → ℝ)
    (hi : 0 < Ideal.absNorm I) (hj : 0 < Ideal.absNorm J)
    (hi' : 0 < Ideal.absNorm I') (hj' : 0 < Ideal.absNorm J')
    (hr : ∀ σ, 0 < r σ) (hr' : ∀ σ, 0 < r' σ) {n : ℕ} (hn : 0 < n)
    (first : sectionHeight I r = sectionHeight (I'*J') (fun σ => n*r' σ))
    (second : sectionHeight I' r' = sectionHeight (I*J) (fun σ => n*r σ)) :
    |sectionHeight I r - sectionHeight I' r'| ≤ log n / 2 := by
  have a := hodge_pullback I J r hi hj hr hn
  have b := hodge_pullback I' J' r' hi' hj' hr' hn
  rw [← second] at a
  rw [← first] at b
  apply differential_variation (d := Module.finrank ℚ K)
    (u := log (Ideal.absNorm J)) (v := log (Ideal.absNorm J'))
  exact ⟨Module.finrank_pos,hn,log_natCast_nonneg _,log_natCast_nonneg _,
    by linarith only [a,b], a⟩

theorem determinant_of_composite {R : Type*} [CommRing R] {g : ℕ}
    (A B : Matrix (Fin g) (Fin g) R) (n : R) (comp : A*B = n • (1 : Matrix (Fin g) (Fin g) R)) :
    A.det * B.det = n^g := by
  rw [← Matrix.det_mul, comp, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]

#print axioms hodge_pullback
#print axioms principal_composition
#print axioms elliptic_hodge_bound
#print axioms dual_hodge_bound
#print axioms determinant_of_composite
end EffectiveModularCurvesAndIsogenies

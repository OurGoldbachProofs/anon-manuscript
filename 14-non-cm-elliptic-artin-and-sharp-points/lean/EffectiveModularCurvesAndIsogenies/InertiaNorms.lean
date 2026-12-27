module
public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveModularCurvesAndIsogenies
open NumberField
open scoped NumberField

/-- Each local residual character is compared with a specified unramified or
    cyclotomic power. Only its error character is killed. -/
theorem inertia_cancel {G A : Type*} [Group G] [CommGroup A]
    (I : Subgroup G) (ρ χ : G →* A) (s : ℕ)
    (tame : ∀ g ∈ I, ∃ e : ℕ, e ∣ 12 ∧ (ρ g / χ g ^ s)^e = 1) :
    ∀ g ∈ I, ρ g ^ 12 = χ g ^ (s*12) := by
  intro g hg
  obtain ⟨e,hd,ht⟩ := tame g hg
  rw [pow_mul, ← div_eq_one, ← div_pow]
  obtain ⟨k,hk⟩ := hd
  rw [hk, pow_mul, ht, one_pow]

theorem least_universal_exponent (k : ℕ) :
    (∀ e ∈ ([1,2,3,4,6] : List ℕ), e ∣ k) ↔ 12 ∣ k := by
  simp
  omega

theorem isogeny_dual_character {A : Type*} [CommGroup A] (a b χ : A) (h : a*b = χ) :
    a^12 * b^12 = χ^12 ∧ (a^12 = χ^6 ↔ b^12 = χ^6) := by
  have t : a^12 * b^12 = χ^6 * χ^6 := by rw [← mul_pow, h, ← pow_add]
  refine ⟨by rw [← mul_pow, h], ?_⟩
  constructor
  · intro h'
    rw [h'] at t
    exact mul_left_cancel t
  · intro h'
    rw [h'] at t
    exact mul_right_cancel t

theorem signed_bad_reduction {A : Type*} [CommMonoid A] (a q ε : A)
    (hs : ε^2 = 1) (h : a = ε ∨ a = ε*q) : a^12 = 1 ∨ a^12 = q^12 := by
  have he : ε^12 = 1 := by rw [show 12 = 2*6 by decide, pow_mul, hs, one_pow]
  rcases h with rfl | rfl
  · exact Or.inl he
  · exact Or.inr (by rw [mul_pow, he, one_mul])

theorem type_two_residue {R : Type*} [CommRing R] [IsDomain R] (a q : R)
    (h : a^12 = q^6) : a^6 = q^3 ∨ a^6 = -(q^3) := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  simpa only [← pow_mul] using h

theorem quadratic_order_norm (x y t m : ℤ) :
    (2*x+t*y)^2 - (t^2-4*m)*y^2 = 4*(x^2+t*x*y+m*y^2) := by ring

theorem quadratic_generator (x y t m : ℤ) :
    Matrix.det !![x,-m*y;y,x+t*y] = x^2+t*x*y+m*y^2 := by
  rw [Matrix.det_fin_two]
  dsimp
  ring

variable {K : Type*} [Field K] [NumberField K]

theorem integral_norm_bound (x : 𝓞 K) (B : ℝ) (_hB : 0 ≤ B)
    (bound : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (x : K)‖ ≤ B) :
    ((Algebra.norm ℤ x).natAbs : ℝ) ≤ B ^ Module.finrank ℚ K := by
  classical
  have eq := Algebra.norm_eq_prod_embeddings ℚ ℂ (x : K)
  rw [← Algebra.coe_norm_int] at eq
  have ha : ((Algebra.norm ℤ x).natAbs : ℝ) =
      ‖∏ σ : K →ₐ[ℚ] ℂ, σ (x : K)‖ := by
    rw [← eq]
    simp
  rw [ha, norm_prod]
  calc
    _ ≤ ∏ _σ : K →ₐ[ℚ] ℂ, B :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun σ _ => bound σ)
    _ = _ := by simp

theorem norm_twelve (α : 𝓞 K) (B : ℝ) (_hB : 0 ≤ B)
    (bound : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (α : K)‖ ≤ B) :
    ((Algebra.norm ℤ (α^12-1)).natAbs : ℝ) ≤ (B^12+1)^Module.finrank ℚ K := by
  apply integral_norm_bound _ _ (by positivity)
  intro σ
  change ‖σ ((α : K)^12-1)‖ ≤ _
  rw [map_sub, map_pow, map_one]
  apply (norm_sub_le _ _).trans
  rw [norm_pow, norm_one]
  gcongr
  exact bound σ

theorem observable_norm (α : 𝓞 K) (I : Ideal (𝓞 K)) {p : ℕ}
    (hp : p ∣ Ideal.absNorm I) (hx : α^12 - 1 ∈ I) (hn : α^12 ≠ 1) :
    p ∣ (Algebra.norm ℤ (α^12-1)).natAbs ∧
      p ≤ (Algebra.norm ℤ (α^12-1)).natAbs := by
  have hd := Ideal.absNorm_dvd_norm_of_mem hx
  rw [Int.natCast_dvd] at hd
  have hz : Algebra.norm ℤ (α^12-1) ≠ 0 := Algebra.norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn)
  exact ⟨hp.trans hd, Nat.le_of_dvd (Int.natAbs_pos.mpr hz) (hp.trans hd)⟩

theorem local_prime_bound (α : 𝓞 K) (I : Ideal (𝓞 K)) {p : ℕ}
    (hp : p ∣ Ideal.absNorm I) (hx : α^12 - 1 ∈ I) (hn : α^12 ≠ 1) (B : ℝ)
    (hB : 0 ≤ B) (bound : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (α : K)‖ ≤ B) :
    (p : ℝ) ≤ (B^12+1)^Module.finrank ℚ K := by
  apply le_trans _ (norm_twelve α B hB bound)
  exact_mod_cast (observable_norm α I hp hx hn).2

#print axioms inertia_cancel
#print axioms least_universal_exponent
#print axioms isogeny_dual_character
#print axioms signed_bad_reduction
#print axioms type_two_residue
#print axioms quadratic_order_norm
#print axioms quadratic_generator
#print axioms integral_norm_bound
#print axioms norm_twelve
#print axioms observable_norm
#print axioms local_prime_bound
end EffectiveModularCurvesAndIsogenies

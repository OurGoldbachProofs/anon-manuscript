module

public import EffectiveMordellLangAndChabauty.PowerProgression
public import EffectiveMordellLangAndChabauty.ZagierFrobenius

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellLangAndChabauty

variable {ι : Type} {K : Type*} [Field K]

def integralModel (s : Finset ι) (c : ι → ℤ) (a b : ι → ℕ) : TorusEquation ι :=
  ⟨s,fun i => a i,fun i => b i,fun i => c i⟩

theorem transportPoint (σ : K →+* ℂ) (s : Finset ι) (c : ι → ℤ) (a b : ι → ℕ)
    {x y : K} {u v : ℂˣ} (hu : u.val = σ x) (hv : v.val = σ y) (n : ℕ)
    (h : ∑ i ∈ s, (c i : K) * (x^n) ^ a i * (y^n) ^ b i = 0) :
    (integralModel s c a b).atPoint (u^n) (v^n) = 0 := by
  simpa [TorusEquation.atPoint, integralModel, character, hu, hv, mul_assoc] using congrArg σ h

variable [NumberField K]

/-- A uniform absolute logarithmic height gap outside a finite set.
The model can be obtained by clearing denominators and Laurent monomials.
No irreducibility or restriction on the degree of the point is needed. -/
theorem effectiveBogomolov (s : Finset ι) (c : ι → ℤ) (a b : ι → ℕ) (D L : ℕ)
    (ha : ∀ i ∈ s, a i ≤ D) (hb : ∀ i ∈ s, b i ≤ D)
    (hc : ∑ i ∈ s, (c i).natAbs ≤ L) (hD : 0 < D)
    (hn : (integralModel s c a b).noTorsionCoset) (σ : K →+* ℂ) :
    let F := integralModel s c a b
    let ε := Real.log 2 / ((D : ℝ) * (1 + s.card * (2*L).factorial : ℕ))
    0 < ε ∧ F.torsionPoints.Finite ∧ F.torsionPoints.ncard ≤ (∑ n ∈ F.exponents, n^2) ∧
      ∀ x y : K, ∀ u v : ℂˣ, u.val = σ x → v.val = σ y →
        (∑ i ∈ s, (c i : K) * x ^ a i * y ^ b i = 0) →
        ((u,v) ∈ F.torsionPoints ∧ weilLog x + weilLog y = 0) ∨
        ε ≤ weilLog x + weilLog y := by
  intro F ε
  obtain ⟨fin,card⟩ := effectiveTorusCount F hn
  have pos : 0 < (D : ℝ) * (1 + s.card * (2*L).factorial : ℕ) := by positivity
  refine ⟨div_pos (Real.log_pos (by norm_num)) pos,fin,card,?_⟩
  intro x y u v hu hv h
  by_cases gap : ε ≤ weilLog x + weilLog y
  · exact Or.inr gap
  have small := (lt_div_iff₀' pos).mp (lt_of_not_ge gap)
  have e : F.atPoint u v = 0 := by
    simpa using transportPoint σ s c a b hu hv 1 (by simpa using h)
  obtain ⟨n,hN,hx,hy⟩ := progressionRigidity F hn (x := u) (y := v)
    (Nat.factorial_ne_zero (2*L)) (fun j hj => transportPoint σ s c a b hu hv _
      (tiny_orbit s c a b D L ha hb hc x y h small j hj.le))
  have transfer (z : K) (w : ℂˣ) (hw : w.val = σ z) (ht : w^n = 1) : weilLog z = 0 := by
    apply weilLog_torsion
    rw [← triangleEmbedding_torsion_iff σ, isOfFinOrder_iff_pow_eq_one]
    exact ⟨n, Nat.pos_of_ne_zero hN, by rw [← hw, ← Units.val_pow_eq_pow_val, ht]; rfl⟩
  exact Or.inl ⟨⟨e,n,hN,hx,hy⟩, by rw [transfer x u hu hx, transfer y v hv hy, add_zero]⟩

#print axioms transportPoint
#print axioms effectiveBogomolov

end EffectiveMordellLangAndChabauty

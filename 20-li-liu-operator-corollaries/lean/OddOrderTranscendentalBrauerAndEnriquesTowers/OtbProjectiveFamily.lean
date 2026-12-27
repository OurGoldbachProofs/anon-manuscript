import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbParameters
import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbLocalRadicals

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Family

variable {ℓ : ℕ} (D : Data ℓ) (L : List ℕ)

abbrev Branch (ℓ : ℕ) := Option (Fin ℓ)

/-- The disjoint union of the binary divisors X^ℓ − c Y^ℓ = 0. -/
def rad : Branch ℓ → ℤ
  | none => ↑(coefficient D L + 1)
  | some i => (-(coefficient D L : ℤ))^(ℓ+L.length) * (↑(coefficient D L+1) : ℤ)^i.val

def Soluble (K : Type*) [Field K] : Prop := ∃ (j : Branch ℓ) (x : K), x^ℓ = rad D L j

theorem rad_ne (j : Branch ℓ) : rad D L j ≠ 0 := by
  have ha := coefficient_pos D L
  cases j with
  | none => simp only [rad]; positivity
  | some i =>
    apply mul_ne_zero
    · exact pow_ne_zero _ (neg_ne_zero.mpr (by positivity))
    · exact pow_ne_zero _ (by positivity)

variable [Fact ℓ.Prime]

theorem projective {K : Type*} [Field K] :
    Soluble D L K ↔ ∃ (j : Branch ℓ) (x y : K),
      x^ℓ = rad D L j * y^ℓ ∧ (x ≠ 0 ∨ y ≠ 0) := by
  constructor
  · rintro ⟨j,x,h⟩
    exact ⟨j,x,1,by rw [h,one_pow,mul_one],Or.inr one_ne_zero⟩
  · rintro ⟨j,x,y,h,hn⟩
    have hy : y ≠ 0 := by
      rintro rfl
      rw [zero_pow (Fact.out : ℓ.Prime).ne_zero,mul_zero] at h
      exact (hn.resolve_right (not_not.mpr rfl)) (eq_zero_of_pow_eq_zero h)
    exact ⟨j,x/y,by rw [div_pow,h,mul_div_cancel_right₀ _ (pow_ne_zero ℓ hy)]⟩

open MvPolynomial

def binary (j : Branch ℓ) : MvPolynomial (Fin 2) ℤ :=
  X 0 ^ ℓ - C (rad D L j) * X 1 ^ ℓ

omit [Fact ℓ.Prime] in
theorem homogeneous (j : Branch ℓ) : (binary D L j).IsHomogeneous ℓ := by
  apply (isHomogeneous_X_pow 0 ℓ).sub
  simpa only [zero_add] using
    (isHomogeneous_C (Fin 2) (rad D L j)).mul (isHomogeneous_X_pow 1 ℓ)

theorem jacobian {K : Type*} [Field K] [CharZero K] (j : Branch ℓ) (u : Fin 2 → K)
    (h : aeval u (binary D L j) = 0) (hu : u 0 ≠ 0 ∨ u 1 ≠ 0) :
    aeval u (pderiv 0 (binary D L j)) ≠ 0 := by
  have hl := (Fact.out : ℓ.Prime).ne_zero
  have hc : (rad D L j : K) ≠ 0 := by exact_mod_cast rad_ne D L j
  have hx : u 0 ≠ 0 := by
    intro hz
    have hy := hu.resolve_left (not_not.mpr hz)
    simp [binary,hz,zero_pow hl,hc,hy] at h
  simp [binary,pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide),
    hl,hx]

theorem real_point : Soluble D L ℝ := by
  refine ⟨none, (↑(coefficient D L+1) : ℝ)^((ℓ : ℝ)⁻¹), ?_⟩
  rw [Real.rpow_inv_natCast_pow (by positivity) (Fact.out : ℓ.Prime).ne_zero,rad]
  norm_cast

theorem padic_point (p : ℕ) [Fact p.Prime] : Soluble D L ℚ_[p] := by
  by_cases h : p = ℓ
  · subst p
    obtain ⟨u,hu⟩ := wild_root _ (wild D L)
    exact ⟨none,u,by rw [hu,rad]; push_cast; rfl⟩
  let a : ZMod p := -(coefficient D L : ZMod p)
  let b : ZMod p := (coefficient D L : ZMod p)+1
  have hab : a+b = 1 := by unfold a b; ring
  have lift (j : Branch ℓ) (x : ZMod p) (hx : x ≠ 0) (he : x^ℓ = rad D L j) :
      Soluble D L ℚ_[p] := by
    exact ⟨j,tame_root h _ (he ▸ pow_ne_zero ℓ hx) x he⟩
  have eqb : (rad D L none : ZMod p) = b := by simp [rad,b]
  have eqa (i : Fin ℓ) : (rad D L (some i) : ZMod p) =
      a^(ℓ+L.length) * b^i.val := by simp [rad,a,b]
  by_cases ha : a = 0
  · rw [ha,zero_add] at hab
    exact lift none 1 one_ne_zero (by rw [one_pow,eqb,hab])
  by_cases hb : b = 0
  · rw [hb,add_zero] at hab
    exact lift (some ⟨0,(Fact.out : ℓ.Prime).pos⟩) 1 one_ne_zero
      (by rw [eqa,hab]; simp)
  have hne := pow_ne_zero (ℓ+L.length) ha
  rcases local_cover (ℓ := ℓ) _ _ hne hb with ⟨x,hx⟩ | ⟨i,x,hx⟩
  · exact ⟨none,tame_root h _ (eqb.symm ▸ hb) x (hx.trans eqb.symm)⟩
  · have hn : (rad D L (some i) : ZMod p) ≠ 0 := by
      rw [eqa]; exact mul_ne_zero hne (pow_ne_zero _ hb)
    exact ⟨some i,tame_root h _ hn x (hx.trans (eqa i).symm)⟩

end Family
end OddOrderTranscendentalBrauerAndEnriquesTowers
end

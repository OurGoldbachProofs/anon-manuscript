import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbCRT

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Counter
def rad : Option (Fin 6) → ℤ
  | none => 6
  | some i => (-5)^7 * 6^i.val

theorem residue : (3:ZMod 7)^2= -5 ∧ (3:ZMod 7)^3=6 ∧
    (∀ x : ZMod 7, x^2 ≠ 6 ∧ x^3 ≠ -5) ∧
    ∀ (x : ZMod 7) (i : Option (Fin 6)), x^6 ≠ rad i := by decide +kernel

local instance seven : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem sixth (a : ℤ) (x : ℚ_[7]) (h : x^6=a) : ∃ v : ZMod 7, v^6=a := by
  have n : ‖x‖ ≤ 1 := by
    by_contra! e
    have b := one_lt_pow₀ e (by decide : 6 ≠ 0)
    rw [← norm_pow,h] at b
    exact b.not_ge (Padic.norm_int_le_one _)
  let y : ℤ_[7] := ⟨x,n⟩
  have e : y^6=a := by
    apply Subtype.ext
    rw [PadicInt.coe_pow,PadicInt.coe_intCast]
    exact h
  exact ⟨PadicInt.toZMod y,by simpa using congrArg PadicInt.toZMod e⟩

theorem noBinary (x y : ℚ_[7]) (n : x ≠ 0 ∨ y ≠ 0) :
    ∏ i : Option (Fin 6), (x^6-rad i*y^6) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _ h
  have e := sub_eq_zero.mp h
  have b : y ≠ 0 := by
    intro z
    exact (n.resolve_right (not_not.mpr z)) (eq_zero_of_pow_eq_zero (by simpa [z] using e : x^6=0))
  obtain ⟨v,m⟩ := sixth (rad i) (x/y)
    (by rw [div_pow,e,mul_div_cancel_right₀ _ (pow_ne_zero 6 b)])
  exact residue.2.2.2 v i m

open MvPolynomial
/-- Coordinates t₁,t₂,s₃,s₄,Y in the chart s₁=s₂=t₃=t₄=X=1. -/
def wall (P V : MvPolynomial (Fin 5) ℚ) :=
  P*(X 2*X 3+X 0*X 1)+X 4^2*V

theorem rankDrop (P V : MvPolynomial (Fin 5) ℚ) :
    aeval (0 : Fin 5 → ℚ) (wall P V)=0 ∧ ∀ i,
    aeval (0 : Fin 5 → ℚ) (pderiv i (wall P V))=0 := by
  simp [wall]

theorem coincident (U V : MvPolynomial (Fin 5) ℚ) (a b : ℚ)
    (h : aeval (0 : Fin 5 → ℚ) U=0) (i : Fin 5) :
    aeval (0 : Fin 5 → ℚ) (C a*U+X 3^2*V)=0 ∧
    aeval (0 : Fin 5 → ℚ) (C b*U+X 4^2*V)=0 ∧
    b*aeval (0 : Fin 5 → ℚ) (pderiv i (C a*U+X 3^2*V)) =
    a*aeval (0 : Fin 5 → ℚ) (pderiv i (C b*U+X 4^2*V)) := by
  simp at h
  simp [h]
  ring
end Counter
end OddOrderTranscendentalBrauerAndEnriquesTowers
end

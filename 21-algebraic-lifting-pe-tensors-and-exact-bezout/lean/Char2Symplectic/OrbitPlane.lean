import Char2Symplectic.Orientation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Network
open Module Polynomial

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- In a plane, if neither orbit is contained in the other's mixed
space, each orbit is a line. The given starting vector rules this out. -/
theorem oneOrbitInside {U V' W Z S : Submodule K V}
    (hs : finrank K S ≤ 2) (hu : U ≤ S) (hv : V' ≤ S)
    (huw : U ≤ W)
    {x : V} (nx : x ≠ 0) (xu : x ∈ U) (xz : x ∈ Z) :
    U ≤ Z ∨ V' ≤ W := by
  by_cases eq : U = S
  · exact Or.inr (hv.trans (eq ▸ huw : S ≤ W))
  have d : finrank K U < finrank K S := Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne hu eq)
  have hx : Submodule.span K {x} ≤ U := (Submodule.span_singleton_le_iff_mem _ _).mpr xu
  have ex : Submodule.span K {x} = U :=
    Submodule.eq_of_le_of_finrank_le hx (by rw [finrank_span_singleton nx]; omega)
  exact Or.inl (ex ▸ ((Submodule.span_singleton_le_iff_mem _ _).mpr xz : Submodule.span K {x} ≤ Z))

/-- Combine the endpoint vanishing tests with the cyclic degree budget. -/
theorem nonzeroSelfExcluded {U V' W Z S : Submodule K V}
    (hs : finrank K S ≤ 2) (hu : U ≤ S) (hv : V' ≤ S)
    (huw : U ≤ W)
    {x : V} (nx : x ≠ 0) (xu : x ∈ U) (xz : x ∈ Z)
    (a b c d e f p δ : K[X]) (u : K)
    (hu' : u ≠ 0) (hp : p.natDegree = 8) (hd : δ.natDegree = 12)
    (ha : a.natDegree ≤ 6) (hb : b.natDegree ≤ 6) (hc : c.natDegree ≤ 7)
    (h₁ : d.natDegree ≤ 7) (h₂ : e.natDegree ≤ 7) (h₃ : f.natDegree ≤ 6)
    (hd₁ : U ≤ Z → d.coeff 7 = 0) (hd₂ : V' ≤ W → e.coeff 7 = 0) :
    ¬ (a*b*c = C u*δ*p ∨ d*e*f = C u*δ*p) := by
  intro he
  obtain ⟨d₁,d₂,_⟩ := saturatedReverse a b c d e f p δ u hu' hp hd ha hb hc h₁ h₂ h₃ he
  rcases oneOrbitInside hs hu hv huw nx xu xz with h|h
  · have nz : d ≠ 0 := by intro h₀; simp [h₀] at d₁
    exact leadingCoeff_ne_zero.mpr nz (by rw [leadingCoeff,d₁,hd₁ h])
  have nz : e ≠ 0 := by intro h₀; simp [h₀] at d₂
  exact leadingCoeff_ne_zero.mpr nz (by rw [leadingCoeff,d₂,hd₂ h])

end Char2Symplectic.Network

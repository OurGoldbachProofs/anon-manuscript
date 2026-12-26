import Char2Symplectic.Suffixes

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Spectrum
open Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The quadratic common factor and its derivative in the neighbouring
operator force a shared eigenvector. The input itself need not be an
eigenvector for the observer. -/
theorem adjacentEigen [CharP K 2] (D B : End K V) (v : V)
    (nv : v ≠ 0) (a : K) (kill : D (D v) = 0) (e : B v = a • v)
    (jet : D (B v) + B (D v) = 0) :
    ∃ u : V, u ≠ 0 ∧ D u = 0 ∧ B u = a • u := by
  by_cases z : D v = 0
  · exact ⟨v,nv,z,e⟩
  rw [e,map_smul] at jet
  have t : a • D v + a • D v = 0 := by
    rw [← two_smul K, CharTwo.two_eq_zero, zero_smul]
  exact ⟨D v,z,kill,add_left_cancel (jet.trans t.symm)⟩

/-- Multiply the commutator by the scalar denominator for the last
resolvent. The right-hand input may now be acted on by A. -/
theorem clearSecondPole (A B G J : End K V) (v v' : V)
    (cancel : Function.LeftInverse J B)
    (step : B (G (A v)) = A (B (G v)))
    (base : v' = G v) :
    G (A v) = J (A (B v')) := by
  rw [base,← step,cancel _]

/-- The last inverse contributes at most a quadratic pole.
Cancelling the invertible first factor identifies the commutator. -/
theorem compareLast (H C : End K V) (v u : V) (a : K) (nz : a ≠ 0)
    (eq : H (v + a • u) = H v + a • C (H v)) :
    C (H v) = H u := by
  rw [map_add,map_smul] at eq
  exact (smul_right_injective V nz (add_left_cancel eq)).symm

/-- Two Jordan pairs give four independent vectors. This also works
if the ambient kernel is not stable under C. -/
theorem twoPairs (C : End K V) (v u w t : V)
    (cv : C v = u) (cu : C u = 0) (cw : C w = t) (ct : C t = 0)
    (ind : ∀ a b : K, a • u + b • t = 0 → a = 0 ∧ b = 0) :
    LinearIndependent K ![v,w,u,t] := by
  rw [Fintype.linearIndependent_iff]
  intro c e
  simp [Fin.sum_univ_succ] at e
  have z := congrArg C e
  simp [cv,cu,cw,ct] at z
  obtain ⟨h₀,h₁⟩ := ind _ _ z
  simp [h₀,h₁] at e
  obtain ⟨h₂,h₃⟩ := ind _ _ e
  intro i
  fin_cases i <;> assumption

theorem fourInKernel [FiniteDimensional K V] (D : End K V) (v w u t : V)
    (dv : D v = 0) (dw : D w = 0) (du : D u = 0) (dt : D t = 0)
    (li : LinearIndependent K ![v,w,u,t]) :
    4 ≤ finrank K (LinearMap.ker D) := by
  let W := LinearMap.ker D
  let f : Fin 4 → W := ![⟨v,dv⟩,⟨w,dw⟩,⟨u,du⟩,⟨t,dt⟩]
  have h : W.subtype ∘ f = ![v,w,u,t] := by
    funext i
    fin_cases i <;> rfl
  rw [← h] at li
  simpa using (LinearIndependent.of_comp W.subtype li).fintype_card_le_finrank

/-- Four independent kernel vectors using a second polynomial E
with simple common factor. Here w = C (B v). Only L w, not w,
is needed in the kernel. -/
theorem simpleIntersection [FiniteDimensional K V]
    (D C J L E : End K V) (v u b : V)
    (nv : v ≠ 0) (nu : u ≠ 0) (cv : C v = u) (cu : C u = 0)
    (lu : L u = 0) (dv : D v = 0) (du : D u = 0) (db : D b = 0)
    (dl : D (L (C b)) = 0) (dj : D (J v) = 0) (ju : J u = 0)
    (hit : D (J (L (C b))) = v) (kill : E (J b) = 0)
    (common : ∀ x, E x = 0 → D (D x) = 0 → D x = 0)
    (small : finrank K (LinearMap.ker D) ≤ 3) : False := by
  have li : LinearIndependent K ![v,u,b,L (C b)] := by
    rw [Fintype.linearIndependent_iff]
    intro c eq
    simp [Fin.sum_univ_succ] at eq
    have t := congrArg (fun x => D (J x)) eq
    simp only [map_add,map_smul,dj,ju,map_zero,smul_zero,zero_add,hit] at t
    have zz : D (c 2 • J b) = 0 := by
      apply common
      · rw [map_smul,kill,smul_zero]
      have h := congrArg D t
      simpa [dv] using h
    rw [map_smul] at zz
    simp [zz,nv] at t
    have y := congrArg (fun x => D (J (L (C x)))) eq
    simp [cv,cu,lu,hit,t,nv] at y
    have z := congrArg C eq
    simp [cv,cu,t,y,nu] at z
    simp [t,y,z,nu] at eq
    intro i
    fin_cases i <;> assumption
  have := fourInKernel D v u b (L (C b)) dv du db dl li
  omega

end Char2Symplectic.Spectrum

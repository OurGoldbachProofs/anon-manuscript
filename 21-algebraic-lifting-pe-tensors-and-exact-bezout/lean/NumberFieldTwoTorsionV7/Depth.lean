import NumberFieldTwoTorsionV7.Paired
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace NumberFieldTwoTorsionV7.Depth
open Separation Paired

/-- The relative change of the point has order d-j. It can be
corrected at b unless this is the very coefficient prescribed. -/
def Level (e d p j : Nat) : Prop :=
  0 < j ∧ j ≤ d ∧ j % 2 = p ∧ 2*e < j+d

theorem choose_level (e d b p : Nat) (eb : b < e) (pos : 0 < b)
    (sh : 2*e ≤ d+b) (hi : d ≤ 2*e) (par : p < 2) :
    (∃ j, Level e d p j ∧ d ≠ j+b) ∨ (e = 2 ∧ d = 3 ∧ b = 1 ∧ p = 0) := by
  by_cases h : d % 2 = p
  · left; exact ⟨d,by unfold Level; omega,by omega⟩
  by_cases eq : b = 1
  · by_cases k : d ≥ e+2
    · left; exact ⟨d-3,by unfold Level; omega,by omega⟩
    right; omega
  left; exact ⟨d-1,by unfold Level; omega,by omega⟩

/-- A nontrivial additive character on a field with more than two
elements has a nonzero kernel element. -/
theorem residue_kernel {k : Type} [Field k] (χ : k → Bool)
    (cancel : ∀ x y, χ x = χ y → χ (x-y) = false)
    (other : ∃ v : k, v ≠ 0 ∧ v ≠ 1) : ∃ u, u ≠ 0 ∧ χ u = false := by
  obtain ⟨v,nz,ne⟩ := other
  have zero : χ 0 = false := by simpa using cancel 0 0 rfl
  by_cases h : χ 1 = false
  · exact ⟨1,one_ne_zero,h⟩
  by_cases g : χ v = false
  · exact ⟨v,nz,g⟩
  exact ⟨v-1,sub_ne_zero.mpr ne,cancel v 1 (by cases hv : χ v <;> cases ht : χ 1 <;> simp_all)⟩

theorem match_lead {k : Type} [Field k] (χ : k → Bool)
    (cancel : ∀ x y, χ x = χ y → χ (x-y) = false)
    (other : ∃ v : k, v ≠ 0 ∧ v ≠ 1) (a : k) (nz : a ≠ 0) :
    ∃ r u, r ≠ 0 ∧ χ u = false ∧ r*u = a := by
  obtain ⟨u,nu,hu⟩ := residue_kernel χ cancel other
  exact ⟨a/u,u,div_ne_zero nz nu,hu,div_mul_cancel₀ _ nu⟩

/-- Exact arithmetic before taking square classes. The scale
of 1/z is z(1-z)(1-hz) modulo squares. -/
theorem infinity_product {R : Type} [Field R] (z h : R) (nz : z ≠ 0) :
    z^4 * (z⁻¹ * (z⁻¹-h) * (z⁻¹-1)) = z * (1-z) * (1-h*z) := by
  field_simp

theorem paired_point {R : Type} [CommRing R] (z h w : R) (kill : z*w = 0) :
    1-z*(1+w) = 1-z ∧ 1-h*(z*(1+w)) = 1-h*z ∧
    z*(1+w)*(1-z*(1+w))*(1-h*(z*(1+w))) = (z*(1-z)*(1-h*z))*(1+w) := by
  have a : z*(1+w) = z := by rw [mul_add,mul_one,kill,add_zero]
  rw [a]
  exact ⟨rfl,rfl,by rw [show (z*(1-z)*(1-h*z))*(1+w) = z*(1+w)*(1-z)*(1-h*z) by ring,a]⟩

theorem leading_difference {R : Type} [CommRing R] (z t : R) :
    (1-z*(1+t)) - (1-z) = -(z*t) := by ring

theorem truncate {R : Type} [CommRing R] (π v w : R) (e d j : Nat)
    (nil : π^(2*e+1) = 0) (size : 2*e < j+d) :
    (π^j*v)*(π^d*w) = 0 := by
  have h : π^(j+d) = 0 := by
    rw [show j+d = 2*e+1+(j+d-(2*e+1)) by omega, pow_add,nil,zero_mul]
  rw [mul_mul_mul_comm,← pow_add,h,zero_mul]

variable {K E F I k : Type} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] [Field k]

structure Layers (P : Boundary K E F I) (e b p : Nat) (k : Type) [Field k] where
  U : Nat → Set E
  top : ∀ x ∈ U (2*e+1), P.output x = 0
  start : P.a ∈ U (2*e-b)
  test : E → Test K
  detects : ∀ d, 2*e ≤ d+b → d ≤ 2*e → ∀ δ ∈ U d, P.output δ ≠ 0 → nonzero (test δ)
  lead : Nat → E → k
  step : ∀ d, 2*e ≤ d+b → d ≤ 2*e → ∀ δ ∈ U d, lead d δ = 0 → δ ∈ U (d+1)
  χ : k → Bool
  cancel : ∀ x y, χ x = χ y → χ (x-y) = false
  point : ∀ d j, 2*e ≤ d+b → Level e d p j → ∀ δ ∈ U d, lead d δ ≠ 0 →
    ∀ r u : k, r ≠ 0 → r*u = lead d δ → (d = j+b → χ u = false) →
      ∀ c, Leading P (test δ) c δ (U (d+1))

theorem all_layers (P : Boundary K E F I) (h : Shallow P)
    (bad : ∀ i, P.nullity i ≠ 0) (e b p : Nat) (G : Layers P e b p k)
    (eb : b < e) (pos : 0 < b) (par : p < 2)
    (edge : e = 2 → b = 1 → p = 0 → (∃ v : k, v ≠ 0 ∧ v ≠ 1) ∨
      ((∀ x ∈ G.U 4, P.output x = 0) → P.output P.a = 0)) :
    P.output P.a = 0 := by
  by_contra ha
  have inductiveStep : ∀ n d : Nat, d+n = 2*e+1 → 2*e ≤ d+b → ∀ δ ∈ G.U d, P.output δ = 0 := by
    intro n
    induction n with
    | zero =>
      intro d hd _
      rw [show d = 2*e+1 by omega]
      exact G.top
    | succ n ih =>
      intro d hd low δ mem
      have hi : d ≤ 2*e := by omega
      have stop := ih (d+1) (by omega) (by omega)
      by_contra nz
      have ln : G.lead d δ ≠ 0 := fun z => nz (stop _ (G.step d low hi δ mem z))
      have test := G.detects d low hi δ mem nz
      apply nz
      apply vanishes P h bad _ test _ _ stop
      rcases choose_level e d b p eb pos low hi par with ⟨j,hj,ne⟩ | ⟨he,dd,bb,pp⟩
      · exact G.point d j low hj δ mem ln 1 (G.lead d δ) one_ne_zero (one_mul _) (fun h' => (ne h').elim)
      rcases edge he bb pp with many | small
      · obtain ⟨r,u,nr,cu,eq⟩ := match_lead G.χ G.cancel many _ ln
        exact G.point d 2 low (by unfold Level; omega) δ mem ln r u nr eq (fun _ => cu)
      rw [dd] at stop
      exact (ha (small stop)).elim
  exact ha (inductiveStep (b+1) (2*e-b) (by omega) (by omega) P.a G.start)

theorem minimum (two : (1 : K)+1 = 0) (P : Boundary K E F I) (h : Shallow P)
    (e b p μ : Nat) (G : Layers P e b p k) (eb : b < e) (pos : 0 < b) (par : p < 2)
    (edge : e = 2 → b = 1 → p = 0 → (∃ v : k, v ≠ 0 ∧ v ≠ 1) ∨
      ((∀ x ∈ G.U 4, P.output x = 0) → P.output P.a = 0))
    (lower : ∀ i, μ ≤ P.nullity i) : μ = 0 := by
  by_contra hn
  have bad : ∀ i, P.nullity i ≠ 0 := fun i h0 => hn (Nat.eq_zero_of_le_zero (h0 ▸ lower i))
  exact idle_choice P two h bad (all_layers P h bad e b p G eb pos par edge)

theorem octic (two : (1 : K)+1 = 0) (P : Boundary K E F I) (h : Shallow P)
    (b p μ : Nat) (G : Layers P 8 b p k)
    (hb : b = 1 ∨ b = 3 ∨ b = 5 ∨ b = 7) (par : p < 2)
    (lower : ∀ i, μ ≤ P.nullity i) : μ = 0 :=
  minimum two P h 8 b p μ G (by omega) (by omega) par (by omega) lower

end NumberFieldTwoTorsionV7.Depth

import TensorRigidity.SeparateLine

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace TensorRigidity.Separate

variable {K W Z : Type*} [Field K] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z]

variable {A B C : W →ₗ[K] Z →ₗ[K] K}
variable [Infinite K] [FiniteDimensional K Z] [FiniteDimensional K W]

/-- Complete the pivot analysis after choosing the basis so that C x = 0. -/
theorem normalized (hZ : 3 < Module.finrank K Z) (hW : 2 < Module.finrank K W)
    {x : W} {a b : Z}
    (full : ∀ z, (∀ y, A y z = 0) → (∀ y, B y z = 0) → (∀ y, C y z = 0) → z = 0)
    (left : ∀ y, (∀ z, A y z = 0) → (∀ z, B y z = 0) → (∀ z, C y z = 0) → y = 0)
    (li : LinearIndependent K ![A, B, C])
    (h : ∀ y, ¬ LinearIndependent K ![A y, B y, C y])
    (ha : A x a = 1) (hb : B x a = 0) (hc : A x b = 0) (hd : B x b = 1)
    (hx : C x = 0) :
    ∃ z, LinearIndependent K ![A.flip z, B.flip z, C.flip z] := by
  have hp := pivot (A := A) (B := B) (C := C) h ha hb hc hd hx
  have hfg : ¬ LinearIndependent K ![C.flip a, C.flip b] :=
    independent_pivot (A := A) (B := B) (C := C) hZ full hp
  by_cases hf : C.flip a = 0
  · have ea (w : W) : C w a = 0 := LinearMap.congr_fun hf w
    have hg : C.flip b ≠ 0 := by
      intro he
      have eb (w : W) : C w b = 0 := LinearMap.congr_fun he w
      apply li.ne_zero 2
      change C = 0
      ext y z
      simpa [ea, eb] using reconstruct (f := C y) ha hb hc hd
        (fun w hw hw' => (hp w hw hw' y).1) z
    have full' (z : Z) (eB : ∀ y, B y z = 0) (eA : ∀ y, A y z = 0) (eC : ∀ y, C y z = 0) :=
      full z eA eB eC
    have left' (y : W) (eB : ∀ z, B y z = 0) (eA : ∀ z, A y z = 0) (eC : ∀ z, C y z = 0) :=
      left y eA eB eC
    obtain ⟨z, he⟩ := dependent_pivot (A := B) (B := A) (C := C) (r := 0)
      hZ hW full' left' ((swap_iff A B C).mpr li)
      (fun y hy => h y ((swap_iff (A y) (B y) (C y)).mp hy))
      hd hc hb ha hx hg (by simp [ea])
    exact ⟨z, (swap_iff (A.flip z) (B.flip z) (C.flip z)).mp he⟩
  obtain ⟨p, he⟩ := LinearMap.surjective_iff_ne_zero.mpr hf 1
  have hg (w : W) : C w b = C p b * C w a := by
    have hh := two_minor (u := C.flip a) (v := C.flip b) hfg p w
    rw [he, one_mul, sub_eq_zero, mul_comm] at hh
    exact hh
  exact dependent_pivot (A := A) (B := B) (C := C) hZ hW full left li h ha hb hc hd hx hf hg

/-- An independent triple with minimal supports of dimensions at least
4 and 3 has a separating single contraction on one side. -/
theorem separate_three (hZ : 3 < Module.finrank K Z) (hW : 2 < Module.finrank K W)
    (li : LinearIndependent K ![A, B, C])
    (full : ∀ z, (∀ y, A y z = 0) → (∀ y, B y z = 0) → (∀ y, C y z = 0) → z = 0)
    (left : ∀ y, (∀ z, A y z = 0) → (∀ z, B y z = 0) → (∀ z, C y z = 0) → y = 0) :
    (∃ y, LinearIndependent K ![A y, B y, C y]) ∨
    (∃ z, LinearIndependent K ![A.flip z, B.flip z, C.flip z]) := by
  by_cases he : ∃ y, LinearIndependent K ![A y, B y, C y]
  · exact Or.inl he
  right
  push Not at he
  by_cases hp : ∃ x, LinearIndependent K ![A x,B x]
  · obtain ⟨x,hx⟩ := hp
    obtain ⟨a,b,ha,hb,hc,hd⟩ := dual_pair (u := A x) (v := B x) hx
    let D := C - C x a • A - C x b • B
    have hd₀ (y : W) (z : Z) : D y z = C y z - C x a * A y z - C x b * B y z := rfl
    have hD : ∀ y, ¬ LinearIndependent K ![A y,B y,D y] :=
      fun y hy => he y ((eliminate_iff (A y) (B y) (C y) (C x a) (C x b)).mp hy)
    have dx : D x = 0 := by
      ext z
      have e := minor_zero (he x) a b z
      simp only [minor, ha, hb, hc, hd] at e
      change D x z = 0
      rw [hd₀]
      linear_combination e
    have li' : LinearIndependent K ![A,B,D] := (eliminate_iff A B C (C x a) (C x b)).mpr li
    have rightD (z : Z) (h₁ : ∀ y, A y z = 0) (h₂ : ∀ y, B y z = 0)
        (h₃ : ∀ y, D y z = 0) : z = 0 :=
      full z h₁ h₂ (fun y => by simpa [hd₀, h₁, h₂] using h₃ y)
    have leftD (y : W) (h₁ : ∀ z, A y z = 0) (h₂ : ∀ z, B y z = 0)
        (h₃ : ∀ z, D y z = 0) : y = 0 :=
      left y h₁ h₂ (fun z => by simpa [hd₀, h₁, h₂] using h₃ z)
    obtain ⟨z,hz⟩ := normalized (A := A) (B := B) (C := D)
      hZ hW rightD leftD li' hD ha hb hc hd dx
    exact ⟨z, (eliminate_iff (A.flip z) (B.flip z) (C.flip z) (C x a) (C x b)).mp hz⟩
  push Not at hp
  obtain ⟨u,a,ha,hA,hB⟩ := pair_line (A := A) (B := B)
    (pair_from_three (u := A) (v := B) (w := C) li) hp
  exact reverse_line (A := A) (B := B) (C := C) hW li left u a ha hA hB

end TensorRigidity.Separate

import TensorRigidity.SeparatePivot

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace TensorRigidity.Separate

variable {K W Z : Type*} [Field K] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z]

theorem reconstruct {u v f : Z →ₗ[K] K} {a b : Z}
    (ha : u a = 1) (hb : v a = 0) (hc : u b = 0) (hd : v b = 1)
    (hf : ∀ z, u z = 0 → v z = 0 → f z = 0) (z : Z) :
    f z = u z * f a + v z * f b := by
  have he := hf (z - u z • a - v z • b) (by simp [ha, hc]) (by simp [hb, hd])
  simp only [map_sub, map_smul, smul_eq_mul] at he
  linear_combination he

variable {A B C : W →ₗ[K] Z →ₗ[K] K}

set_option maxHeartbeats 500000 in
/-- When the projected third row has a one-dimensional image, a shear
produces another row with the same image. -/
theorem common_image [Infinite K] [FiniteDimensional K Z] (hZ : 3 < Module.finrank K Z)
    {x : W} {a b : Z} {r : K}
    (full : ∀ z, (∀ y, A y z = 0) → (∀ y, B y z = 0) → (∀ y, C y z = 0) → z = 0)
    (h : ∀ y, ¬ LinearIndependent K ![A y, B y, C y])
    (ha : A x a = 1) (hb : B x a = 0) (hc : A x b = 0) (hd : B x b = 1)
    (hx : C x = 0) (hf : C.flip a ≠ 0) (hg : ∀ y, C y b = r * C y a) :
    let D := A + r • B
    let u := D x
    (∀ y z, D y z = u z * D y a) ∧ ∀ y z, C y z = u z * C y a := by
  let D := A + r • B
  have hD (y : W) (z : Z) : D y z = A y z + r * B y z := rfl
  have hp := pivot (A := A) (B := B) (C := C) h ha hb hc hd hx
  have kill (z : Z) (hz : A x z = 0) (hz' : B x z = 0) (y : W) : D y z = 0 := by
    refine zero_factor (v := D.flip z) hf ?_ y
    intro w
    have he := (hp z hz hz' w).2
    rw [hg] at he
    change C w a * D w z = 0
    rw [hD]
    linear_combination he
  obtain ⟨c, hn, h₁, h₂, _⟩ := kill_three hZ (A x) (B x) 0
  have hB : B.flip c ≠ 0 := by
    intro he
    have he' (y : W) : B y c = 0 := LinearMap.congr_fun he y
    apply hn
    apply full c _ he' (fun y => (hp c h₁ h₂ y).1)
    intro y
    have hk := kill c h₁ h₂ y
    simpa only [hD, he', mul_zero, add_zero] using hk
  have ratio (y : W) : D y b = r * D y a := by
    apply sub_eq_zero.mp
    refine zero_third (w := D.flip b - r • D.flip a) hf hB ?_ y
    intro w
    have he := minor_zero (h w) a b c
    have ec : A w c = -(r * B w c) := by
      exact eq_neg_of_add_eq_zero_left (kill c h₁ h₂ w)
    unfold minor at he
    rw [(hp c h₁ h₂ w).1, ec, hg] at he
    change C w a * B w c * (D w b - r * D w a) = 0
    rw [hD, hD]
    linear_combination he
  constructor
  · intro y z
    change D y z = D x z * D y a
    have hh := reconstruct (f := D y) ha hb hc hd (fun w hw hw' => kill w hw hw' y) z
    rw [ratio] at hh
    rw [hh, hD x]
    ring
  · intro y z
    change C y z = D x z * C y a
    have hh := reconstruct (f := C y) ha hb hc hd (fun w hw hw' => (hp w hw hw' y).1) z
    rw [hg] at hh
    rw [hh, hD x]
    ring

/-- The rank-one branch gives a reverse separating contraction. -/
theorem dependent_pivot [Infinite K] [FiniteDimensional K Z] [FiniteDimensional K W]
    (hZ : 3 < Module.finrank K Z) (hW : 2 < Module.finrank K W)
    {x : W} {a b : Z} {r : K}
    (full : ∀ z, (∀ y, A y z = 0) → (∀ y, B y z = 0) → (∀ y, C y z = 0) → z = 0)
    (left : ∀ y, (∀ z, A y z = 0) → (∀ z, B y z = 0) → (∀ z, C y z = 0) → y = 0)
    (li : LinearIndependent K ![A, B, C])
    (h : ∀ y, ¬ LinearIndependent K ![A y, B y, C y])
    (ha : A x a = 1) (hb : B x a = 0) (hc : A x b = 0) (hd : B x b = 1)
    (hx : C x = 0) (hf : C.flip a ≠ 0) (hg : ∀ y, C y b = r * C y a) :
    ∃ z, LinearIndependent K ![A.flip z, B.flip z, C.flip z] := by
  let D := A + r • B
  have hu : D x a = 1 := by simp [D, ha, hb]
  obtain ⟨eD,eC⟩ := common_image (A := A) (B := B) (C := C) hZ full h ha hb hc hd hx hf hg
  have li' : LinearIndependent K ![D, C, B] := (shear_iff A B C r).mpr li
  have left' (y : W) (h₁ : ∀ z, D y z = 0) (h₂ : ∀ z, C y z = 0) (h₃ : ∀ z, B y z = 0) : y = 0 :=
    left y (fun z => by simpa [D, h₃] using h₁ z) h₃ h₂
  obtain ⟨z, he⟩ := reverse_line (A := D) (B := C) (C := B) hW li' left' (D x) a hu eD eC
  exact ⟨z, (shear_iff (A.flip z) (B.flip z) (C.flip z) r).mp he⟩

end TensorRigidity.Separate

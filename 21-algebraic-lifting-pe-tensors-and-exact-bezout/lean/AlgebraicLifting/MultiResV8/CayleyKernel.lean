import AlgebraicLifting.MultiResV8.CayleyForm

/-! Conormals of rank-one slices and the zero-slice case. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResV8.Cayley
open Matrix
variable {R : Type} [CommRing R]

variable {K : Type} [Field K] {T : Tensor K} {x y z : Vec K} {M : Mat K}

theorem completion (hy : y ≠ 0) : ∃ P : Mat K, P 0 = y ∧ P.det ≠ 0 := by
  by_cases h : y 0 = 0
  · have h' : y 1 ≠ 0 := fun h1 => hy (by funext i; fin_cases i; exact h; exact h1)
    exact ⟨Matrix.of ![y,![1,0]],rfl,by simp [det_fin_two,h']⟩
  exact ⟨Matrix.of ![y,![0,1]],rfl,by simp [det_fin_two,h]⟩

theorem corner_entry (P M Q : Mat K) :
    (P * M * Qᵀ) 0 0 = P 0 ⬝ᵥ (M *ᵥ Q 0) := by
  rw [dotProduct_mulVec]
  rfl

theorem pair_iff (hm : M ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hl : y ᵥ* M = 0) (hr : M *ᵥ z = 0) (N : Mat K) :
    pair M N = 0 ↔ y ⬝ᵥ (N *ᵥ z) = 0 := by
  obtain ⟨P,hP,hp⟩ := completion hy
  obtain ⟨Q,hQ,hq⟩ := completion hz
  have hq' : Qᵀ.det ≠ 0 := by rwa [det_transpose]
  have h₀ (j : Fin 2) : (P * M * Qᵀ) 0 j = 0 := by
    change P 0 ᵥ* M ⬝ᵥ Q j = 0
    rw [hP,hl,zero_dotProduct]
  have h₁ (i : Fin 2) : (P * M * Qᵀ) i 0 = 0 := by
    change P i ᵥ* M ⬝ᵥ Q 0 = 0
    rw [← dotProduct_mulVec,hQ,hr,dotProduct_zero]
  have h₂ : (P * M * Qᵀ) 1 1 ≠ 0 := by
    intro he
    apply hm
    apply ((Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr hp)).mul_left_cancel
    apply ((Matrix.isUnit_iff_isUnit_det Qᵀ).mpr (isUnit_iff_ne_zero.mpr hq')).mul_right_cancel
    rw [mul_zero,zero_mul]
    ext i j
    fin_cases i <;> fin_cases j
    · exact h₀ 0
    · exact h₀ 1
    · exact h₁ 1
    exact he
  rw [← mul_eq_zero_iff_left hp,← mul_eq_zero_iff_right hq',← pair_change,
    pair_formula,h₀,h₀,h₁,corner_entry,hP,hQ]
  simp only [zero_mul,zero_add,sub_zero,mul_eq_zero_iff_left h₂]

theorem orthogonal (v : Vec K) : ∃ y : Vec K, y ≠ 0 ∧ y ⬝ᵥ v = 0 := by
  by_cases h : v 0 = 0
  · refine ⟨![1,0],fun he => ?_,by simp [dotProduct,Fin.sum_univ_two,h]⟩
    simpa using congrFun he 0
  refine ⟨![v 1,-v 0],fun he => ?_,by simp [dotProduct,Fin.sum_univ_two,mul_comm]⟩
  have e := congrFun he 1
  simp [h] at e

theorem zero_slice (hx : x ≠ 0) (hm : pencil T x = 0) :
    ∃ y z, y ≠ 0 ∧ z ≠ 0 ∧ dx T y z = 0 := by
  let z : Vec K := ![1,0]
  have hz : z ≠ 0 := by intro he; simpa [z] using congrFun he 0
  have e (y : Vec K) : x 0 * dx T y z 0 + x 1 * dx T y z 1 = 0 := by
    rw [← expand,form,hm,zero_mulVec,dotProduct_zero]
  by_cases h : x 0 = 0
  · have h' : x 1 ≠ 0 := fun h1 => hx (by funext i; fin_cases i; exact h; exact h1)
    obtain ⟨y,hy,h₀⟩ := orthogonal ((T 0) *ᵥ z)
    refine ⟨y,z,hy,hz,?_⟩
    funext i
    fin_cases i
    · exact h₀
    have hh := e y
    rw [h,zero_mul,zero_add] at hh
    exact (mul_eq_zero.mp hh).resolve_left h'
  obtain ⟨y,hy,h₁⟩ := orthogonal ((T 1) *ᵥ z)
  refine ⟨y,z,hy,hz,?_⟩
  funext i
  fin_cases i
  · have hh := e y
    rw [show dx T y z 1 = 0 from h₁,mul_zero,add_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left h
  exact h₁

def DoubleRoot (T : Tensor K) : Prop :=
  ∃ x : Vec K, x ≠ 0 ∧ (pencil T x).det = 0 ∧ ∀ i, pair (pencil T x) (T i) = 0

theorem singular_double_root (T : Tensor K) : Singular T ↔ DoubleRoot T := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,_,h₀,h₁,h₂⟩
    refine ⟨x,hx,Matrix.exists_mulVec_eq_zero_iff.mp ⟨z,hz,h₁⟩,fun i => ?_⟩
    by_cases hm : pencil T x = 0
    · simp [hm,pair_formula]
    exact (pair_iff hm hy hz h₂ h₁ _).mpr (congrFun h₀ i)
  rintro ⟨x,hx,hd,hp⟩
  by_cases hm : pencil T x = 0
  · obtain ⟨y,z,hy,hz,h₀⟩ := zero_slice hx hm
    exact ⟨x,y,z,hx,hy,hz,by simp [form,hm],h₀,by simp [dy,hm],by simp [dz,hm]⟩
  obtain ⟨z,hz,h₁⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  obtain ⟨y,hy,h₂⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr ((det_transpose (pencil T x)).trans hd)
  rw [mulVec_transpose] at h₂
  exact ⟨x,y,z,hx,hy,hz,by rw [form,h₁,dotProduct_zero],
    funext fun i => (pair_iff hm hy hz h₂ h₁ _).mp (hp i),h₁,h₂⟩

end AlgebraicLifting.MultiResV8.Cayley

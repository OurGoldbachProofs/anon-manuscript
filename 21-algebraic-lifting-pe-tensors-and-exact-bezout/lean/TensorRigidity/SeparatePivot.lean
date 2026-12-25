import TensorRigidity.SeparatePair

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace TensorRigidity.Separate

variable {K W Z : Type*} [Field K] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z]

def minor (u v w : Z →ₗ[K] K) (a b c : Z) : K :=
  u a * (v b * w c - v c * w b) -
  u b * (v a * w c - v c * w a) +
  u c * (v a * w b - v b * w a)

theorem minor_zero {u v w : Z →ₗ[K] K} (h : ¬ LinearIndependent K ![u, v, w]) (a b c : Z) :
    minor u v w a b c = 0 := by
  rw [three_iff] at h
  push Not at h
  obtain ⟨r, s, t, he, hn⟩ := h
  have e (x : Z) : r * u x + s * v x + t * w x = 0 := by
    simpa using LinearMap.congr_fun he x
  unfold minor
  by_cases hr : r = 0
  · by_cases hs : s = 0
    · have ht : t ≠ 0 := by tauto
      apply mul_left_cancel₀ ht
      linear_combination (u b * v c - u c * v b) * e a + (u c * v a - u a * v c) * e b +
        (u a * v b - u b * v a) * e c
    apply mul_left_cancel₀ hs
    linear_combination (w b * u c - w c * u b) * e a + (w c * u a - w a * u c) * e b +
      (w a * u b - w b * u a) * e c
  apply mul_left_cancel₀ hr
  linear_combination (v b * w c - v c * w b) * e a + (v c * w a - v a * w c) * e b +
    (v a * w b - v b * w a) * e c

/-- Two coefficients suffice, including in characteristic two. -/
theorem quadratic_zero [Infinite K] {a b : K} (h : ∀ t : K, t ^ 2 * a + t * b = 0) :
    a = 0 ∧ b = 0 := by
  classical
  obtain ⟨u, hu⟩ := Finset.exists_notMem ({0, 1} : Finset K)
  simp at hu
  have ha : a = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero hu.1 (sub_ne_zero.mpr hu.2))
    linear_combination h u - u * h 1
  exact ⟨ha, by simpa [ha] using h 1⟩

theorem zero_third [Infinite K] {u v w : W →ₗ[K] K} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : ∀ y, (u y * v y) * w y = 0) : ∀ y, w y = 0 := by
  obtain ⟨x, hx⟩ : ∃ x, u x * v x ≠ 0 := by
    by_contra! he
    exact hv (LinearMap.ext (zero_factor hu he))
  have hw := (mul_eq_zero.mp (h x)).resolve_left hx
  intro y
  have e : (u x * v x) * w y = 0 := by
    refine (quadratic_zero (b := (u x * v y + u y * v x) * w y) ?_).1
    intro t
    have ht := h (y + t • x)
    simp only [map_add, map_smul, smul_eq_mul, hw] at ht
    linear_combination ht - h y
  exact (mul_eq_zero.mp e).resolve_left hx

theorem shear_iff (u v w : W) (r : K) :
    LinearIndependent K ![u+r • v,w,v] ↔ LinearIndependent K ![u,v,w] := by
  rw [three_iff, three_iff]
  constructor
  · intro h a b c he
    obtain ⟨ha, hc, hb⟩ := h a c (b-a*r) (by
      linear_combination (norm := module) he)
    exact ⟨ha, by simpa [ha] using hb, hc⟩
  · intro h a b c he
    obtain ⟨ha, hc, hb⟩ := h a (c+a*r) b (by
      linear_combination (norm := module) he)
    exact ⟨ha, hb, by simpa [ha] using hc⟩

theorem swap_iff (u v w : W) :
    LinearIndependent K ![v,u,w] ↔ LinearIndependent K ![u,v,w] := by
  rw [three_iff, three_iff]
  constructor <;> intro h a b c he <;>
    obtain ⟨hb, ha, hc⟩ := h b a c (by rw [add_comm (b • _)]; exact he) <;>
    exact ⟨ha,hb,hc⟩

theorem eliminate_iff (u v w : W) (r s : K) :
    LinearIndependent K ![u,v,w-r • u-s • v] ↔ LinearIndependent K ![u,v,w] := by
  rw [three_iff, three_iff]
  constructor
  · intro h a b c he
    obtain ⟨ha, hb, hc⟩ := h (a+c*r) (b+c*s) c (by
      linear_combination (norm := module) he)
    exact ⟨by simpa [hc] using ha, by simpa [hc] using hb, hc⟩
  · intro h a b c he
    obtain ⟨ha, hb, hc⟩ := h (a-c*r) (b-c*s) c (by
      linear_combination (norm := module) he)
    exact ⟨by simpa [hc] using ha, by simpa [hc] using hb, hc⟩

variable {A B C : W →ₗ[K] Z →ₗ[K] K}

set_option maxHeartbeats 650000 in
/-- Restrictions obtained by testing the minor at y+t x, where the third map
vanishes at x and the first two rows have a right inverse on a,b. -/
theorem pivot [Infinite K] {x : W} {a b : Z}
    (h : ∀ y, ¬ LinearIndependent K ![A y, B y, C y])
    (ha : A x a = 1) (hb : B x a = 0) (hc : A x b = 0) (hd : B x b = 1)
    (hx : C x = 0) (z : Z) (hz : A x z = 0) (hz' : B x z = 0) (y : W) :
    C y z = 0 ∧ C y a * A y z + C y b * B y z = 0 := by
  have e (t : K) : t ^ 2 * C y z + t *
      ((A y a + B y b) * C y z - (C y a * A y z + C y b * B y z)) = 0 := by
    have ht := minor_zero (h (y + t • x)) a b z
    have h0 := minor_zero (h y) a b z
    unfold minor at ht h0
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, ha, hb, hc, hd, hx, hz, hz', LinearMap.zero_apply] at ht
    linear_combination ht - h0
  obtain ⟨h₁,h₂⟩ := quadratic_zero e
  exact ⟨h₁, by simpa only [h₁, mul_zero, zero_sub, neg_eq_zero] using h₂⟩

/-- The rank-two branch of the pivot calculation. -/
theorem independent_pivot [FiniteDimensional K Z] (hz : 3 < Module.finrank K Z)
    {x : W} {a b : Z}
    (full : ∀ z, (∀ y, A y z = 0) → (∀ y, B y z = 0) → (∀ y, C y z = 0) → z = 0)
    (hp : ∀ z, A x z = 0 → B x z = 0 → ∀ y,
      C y z = 0 ∧ C y a * A y z + C y b * B y z = 0)
    (h : LinearIndependent K ![C.flip a, C.flip b]) : False := by
  obtain ⟨p, q, hp₁, hp₂, hq₁, hq₂⟩ := dual_pair (u := C.flip a) (v := C.flip b) h
  change C p a = 1 at hp₁
  change C p b = 0 at hp₂
  change C q a = 0 at hq₁
  change C q b = 1 at hq₂
  obtain ⟨z, hn, h₁, h₂, h₃⟩ := kill_three hz (A x) (B x) (B p)
  have e (y : W) := (hp z h₁ h₂ y).2
  have ea : A p z = 0 := by simpa [hp₁, hp₂] using e p
  have hA (y : W) : A y z = 0 := by
    have he := e (p + y)
    simp only [map_add, LinearMap.add_apply, hp₁, hp₂, h₃, ea] at he
    linear_combination he - e y
  have hB (y : W) : B y z = 0 := by
    have eb : B q z = 0 := by simpa [hq₁, hq₂] using e q
    have he := e (q + y)
    simp only [map_add, LinearMap.add_apply, hq₁, hq₂, hA, eb] at he
    have e' := e y
    rw [hA] at e'
    linear_combination he - e'
  exact hn (full z hA hB fun y => (hp z h₁ h₂ y).1)

end TensorRigidity.Separate

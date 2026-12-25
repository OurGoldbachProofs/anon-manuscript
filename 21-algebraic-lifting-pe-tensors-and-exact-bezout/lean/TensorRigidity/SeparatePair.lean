import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace TensorRigidity.Separate

variable {K W Z : Type*} [Field K] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z]

/-- The coefficient criterion for three ordered vectors. -/
theorem three_iff {u v w : W} :
    LinearIndependent K ![u, v, w] ↔
      ∀ a b c : K, a • u + b • v + c • w = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h a b c he
    have ht := h ![a, b, c] (by simpa [Fin.sum_univ_three] using he)
    exact ⟨ht 0, ht 1, ht 2⟩
  · intro h f he i
    obtain ⟨h₀, h₁, h₂⟩ := h (f 0) (f 1) (f 2) (by simpa [Fin.sum_univ_three] using he)
    fin_cases i <;> assumption

theorem pair_from_three {u v w : W} (h : LinearIndependent K ![u, v, w]) :
    LinearIndependent K ![u, v] := by
  apply LinearIndependent.pair_iff.mpr
  intro a b hab
  have t := three_iff.mp h a b 0 (by simpa using hab)
  exact ⟨t.1, t.2.1⟩

theorem dual_pair {u v : W →ₗ[K] K} (h : LinearIndependent K ![u, v]) :
    ∃ a b, u a = 1 ∧ v a = 0 ∧ u b = 0 ∧ v b = 1 := by
  obtain ⟨p, hp⟩ := LinearMap.surjective_iff_ne_zero.mpr (show u ≠ 0 from h.ne_zero 0) 1
  have hd : v - v p • u ≠ 0 := by
    intro he
    apply one_ne_zero (α := K)
    exact (LinearIndependent.pair_iff.mp h (-(v p)) 1 (by
      simpa [sub_eq_add_neg, add_comm] using he)).2
  obtain ⟨q, hq⟩ := LinearMap.surjective_iff_ne_zero.mpr hd 1
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hq
  let b := q - u q • p
  have hub : u b = 0 := by simp [b, hp]
  have hvb : v b = 1 := by simpa [b, mul_comm] using hq
  exact ⟨p - v p • b, b, by simp [hp, hub], by simp [hvb], hub, hvb⟩

theorem kill_two [FiniteDimensional K W] (h : 2 < Module.finrank K W)
    (u v : W →ₗ[K] K) : ∃ x, x ≠ 0 ∧ u x = 0 ∧ v x = 0 := by
  obtain ⟨x, he, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := u.prod v) (by simpa using h))
  exact ⟨x, hx, congrArg Prod.fst (LinearMap.mem_ker.mp he),
    congrArg Prod.snd (LinearMap.mem_ker.mp he)⟩

theorem kill_three [FiniteDimensional K Z] (h : 3 < Module.finrank K Z)
    (u v w : Z →ₗ[K] K) : ∃ x, x ≠ 0 ∧ u x = 0 ∧ v x = 0 ∧ w x = 0 := by
  obtain ⟨x, he, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := u.prod (v.prod w)) (by simpa using h))
  have t := LinearMap.mem_ker.mp he
  exact ⟨x, hx, congrArg Prod.fst t, congrArg (fun p => p.2.1) t, congrArg (fun p => p.2.2) t⟩

/-- A product of two linear forms can vanish identically only for a zero factor. -/
theorem zero_factor {u v : W →ₗ[K] K} (hu : u ≠ 0) (h : ∀ x, u x * v x = 0) :
    ∀ x, v x = 0 := by
  obtain ⟨y, hy⟩ := LinearMap.surjective_iff_ne_zero.mpr hu 1
  have hv : v y = 0 := by simpa [hy] using h y
  intro x
  by_cases hux : u x = 0
  · simpa [hy, hv, hux] using h (x+y)
  exact (mul_eq_zero.mp (h x)).resolve_left hux

theorem two_minor {u v : W →ₗ[K] K} (h : ¬ LinearIndependent K ![u, v]) (p q : W) :
    u p * v q - u q * v p = 0 := by
  rw [LinearIndependent.pair_iff] at h
  push Not at h
  obtain ⟨a, b, he, hn⟩ := h
  have e (x : W) : a * u x + b * v x = 0 := by
    simpa using LinearMap.congr_fun he x
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by tauto
    apply mul_left_cancel₀ hb
    linear_combination u p * e q - u q * e p
  apply mul_left_cancel₀ ha
  linear_combination v q * e p - v p * e q

variable {A B C : W →ₗ[K] Z →ₗ[K] K}

/-- If two independent forms are pointwise dependent after contraction in W,
their images in the dual of Z lie on one line. -/
theorem pair_line (h : LinearIndependent K ![A, B])
    (hl : ∀ x, ¬ LinearIndependent K ![A x, B x]) :
    ∃ (u : Z →ₗ[K] K) (a : Z), u a = 1 ∧
      (∀ y z, A y z = u z * A y a) ∧ ∀ y z, B y z = u z * B y a := by
  have hn : ∃ x, A x ≠ 0 := by
    by_contra! h0
    exact h.ne_zero 0 (show A = 0 from LinearMap.ext h0)
  obtain ⟨x, hx⟩ := hn
  obtain ⟨a, ha⟩ := LinearMap.surjective_iff_ne_zero.mpr hx 1
  have e (y : W) (z : Z) : A y a * B y z - A y z * B y a = 0 := two_minor (hl y) a z
  have scale (y : W) (z : Z) (hz : A x z = 0) : B y z = B x a * A y z := by
    have he := e (x + y) z
    simp only [map_add, LinearMap.add_apply, ha, hz] at he
    have eb : B x z = 0 := by simpa [ha, hz] using e x z
    rw [eb] at he
    linear_combination he - e y z
  let d := B.flip a - B x a • A.flip a
  have hd : d ≠ 0 := by
    intro hd
    have eq : -(B x a) • A + (1 : K) • B = 0 := by
      ext y z
      have hdy : B y a - B x a * A y a = 0 := by
        simpa only [d, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.flip_apply, smul_eq_mul, LinearMap.zero_apply] using LinearMap.congr_fun hd y
      have he := scale y (z - A x z • a) (by simp [ha])
      simp only [map_sub, map_smul, smul_eq_mul] at he
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
      linear_combination he + A x z * hdy
    exact one_ne_zero (α := K) ((LinearIndependent.pair_iff (R := K) (x := A) (y := B)).mp h (-(B x a)) 1 eq).2
  have kill (z : Z) (hz : A x z = 0) (y : W) : A y z = 0 ∧ B y z = 0 := by
    have hA : A y z = 0 := by
      refine zero_factor (v := A.flip z) hd ?_ y
      intro w
      have he := e w z
      rw [scale w z hz] at he
      simp only [d, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.flip_apply, smul_eq_mul]
      linear_combination -he
    exact ⟨hA, by rw [scale y z hz, hA, mul_zero]⟩
  refine ⟨A x, a, ha, ?_, ?_⟩
  · intro y z
    simpa [sub_eq_zero] using (kill (z - A x z • a) (by simp [ha]) y).1
  · intro y z
    simpa [sub_eq_zero] using (kill (z - A x z • a) (by simp [ha]) y).2

/-- The dimension-two case, in fact valid over every field. -/
theorem separate_two [FiniteDimensional K Z] (hz : 1 < Module.finrank K Z)
    (h : LinearIndependent K ![A, B])
    (full : ∀ z, (∀ y, A y z = 0) → (∀ y, B y z = 0) → z = 0) :
    ∃ x, LinearIndependent K ![A x, B x] := by
  by_contra! hl
  obtain ⟨u, a, _, hA, hB⟩ := pair_line (A := A) (B := B) h hl
  obtain ⟨z, he, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := u) (by simpa using hz))
  have hu := LinearMap.mem_ker.mp he
  exact hn (full z (fun y => by rw [hA y z, hu, zero_mul]) (fun y => by rw [hB y z, hu, zero_mul]))

/-- Reverse separation when two rows have a common one-dimensional image. -/
theorem reverse_line [FiniteDimensional K W] (hw : 2 < Module.finrank K W)
    (h : LinearIndependent K ![A, B, C])
    (full : ∀ y, (∀ z, A y z = 0) → (∀ z, B y z = 0) → (∀ z, C y z = 0) → y = 0)
    (u : Z →ₗ[K] K) (a : Z) (ha : u a = 1)
    (hA : ∀ y z, A y z = u z * A y a) (hB : ∀ y z, B y z = u z * B y a) :
    ∃ z, LinearIndependent K ![A.flip z, B.flip z, C.flip z] := by
  obtain ⟨y, hne, hy, hy'⟩ := kill_two hw (A.flip a) (B.flip a)
  change A y a = 0 at hy
  change B y a = 0 at hy'
  have ea (z : Z) : A y z = 0 := by rw [hA y z, hy, mul_zero]
  have eb (z : Z) : B y z = 0 := by rw [hB y z, hy', mul_zero]
  obtain ⟨z, hz, hc⟩ : ∃ z, u z ≠ 0 ∧ C y z ≠ 0 := by
    by_contra! hx
    have hu : u ≠ 0 := fun he => one_ne_zero (α := K) (ha.symm.trans (by rw [he]; rfl))
    apply hne
    apply full y ea eb
    apply zero_factor (v := C y) hu
    intro z
    by_cases hz : u z = 0
    · rw [hz, zero_mul]
    rw [hx z hz, mul_zero]
  refine ⟨z, (three_iff (u := A.flip z) (v := B.flip z) (w := C.flip z)).mpr ?_⟩
  intro r s t he
  have ht : t = 0 := by
    have hr : t * C y z = 0 := by simpa [ea, eb] using LinearMap.congr_fun he y
    exact (mul_eq_zero.mp hr).resolve_right hc
  have hp : r • A + s • B = 0 := by
    ext w b
    have e : u z * (r * A w a + s * B w a) = 0 := by
      have hh : r * A w z + s * B w z = 0 := by simpa [ht] using LinearMap.congr_fun he w
      rw [hA w z, hB w z] at hh
      linear_combination hh
    have e' := (mul_eq_zero.mp e).resolve_left hz
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
    rw [hA w b, hB w b]
    linear_combination u b * e'
  obtain ⟨hr, hs⟩ := (LinearIndependent.pair_iff (R := K) (x := A) (y := B)).mp
    (pair_from_three (u := A) (v := B) (w := C) h) r s hp
  exact ⟨hr, hs, ht⟩

end TensorRigidity.Separate

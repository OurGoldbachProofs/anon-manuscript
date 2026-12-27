import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace QuadraticFormsAndSpinorGenera
namespace Pfister

noncomputable section

universe u v
variable {K : Type u} [Field K]

variable {V : Type v} [AddCommGroup V] [Module K V]

/-- A similarity with specified multiplier, witnessed by a linear automorphism. -/
def Similar (q : QuadraticForm K V) (a : K) : Prop :=
  ∃ e : V ≃ₗ[K] V, ∀ x, q (e x) = a * q x

/-- Every nonzero value occurs as a similarity factor. -/
def SimilarValues (q : QuadraticForm K V) : Prop :=
  ∀ x, q x ≠ 0 → Similar q (q x)

variable {q : QuadraticForm K V} {a b : K}

theorem Similar.mul (ha : Similar q a) (hb : Similar q b) : Similar q (a * b) := by
  obtain ⟨e, he⟩ := ha
  obtain ⟨f, hf⟩ := hb
  exact ⟨f.trans e, fun x => by rw [LinearEquiv.trans_apply, he, hf, mul_assoc]⟩

theorem Similar.div (ha : Similar q a) (hb : Similar q b) (hn : b ≠ 0) :
    Similar q (a / b) := by
  obtain ⟨e, he⟩ := ha
  obtain ⟨f, hf⟩ := hb
  refine ⟨f.symm.trans e, fun x => ?_⟩
  have h := hf (f.symm x)
  rw [LinearEquiv.apply_symm_apply] at h
  rw [LinearEquiv.trans_apply, he, h]
  field_simp

def double (q : QuadraticForm K V) (a : K) : QuadraticForm K (V × V) :=
  q.prod ((-a) • q)

theorem double_apply (q : QuadraticForm K V) (a : K) (z : V × V) :
    double q a z = q z.1 - a * q z.2 := by
  simp [double, sub_eq_add_neg]

theorem Similar.doubleLift (ha : Similar q a) (b : K) : Similar (double q b) a := by
  obtain ⟨e, he⟩ := ha
  refine ⟨e.prodCongr e, fun ⟨x,y⟩ => ?_⟩
  rw [double_apply, double_apply]
  change q (e x) - b * q (e y) = a * (q x - b * q y)
  rw [he, he]
  ring

theorem swap_similar (q : QuadraticForm K V) (ha : a ≠ 0) : Similar (double q a) (-a) := by
  let e := (LinearEquiv.prodComm K V V).trans
    ((LinearEquiv.smulOfNeZero K V a ha).prodCongr (LinearEquiv.refl K V))
  refine ⟨e, fun ⟨x,y⟩ => ?_⟩
  rw [double_apply, double_apply]
  change q (a • y) - a * q x = -a * (q x - a * q y)
  rw [q.map_smul, smul_eq_mul]
  ring

/-- The square of this binary transformation is scalar multiplication by 1 − b. -/
def mix (V : Type v) [AddCommGroup V] [Module K V] (b : K) :
    V × V →ₗ[K] V × V :=
  let f := LinearMap.fst K V V
  let g := LinearMap.snd K V V
  (f - b • g).prod (f - g)

theorem mix_injective (hb : 1 - b ≠ 0) : Function.Injective (mix V b) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨x,y⟩ h
  change (x - b • y, x - y) = (0,0) at h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  have hxy := sub_eq_zero.mp h₂
  subst x
  have h₃ : (1 - b) • y = 0 := by rw [sub_smul, one_smul, h₁]
  rw [(smul_eq_zero.mp h₃).resolve_left hb]
  rfl

theorem mix_similar [FiniteDimensional K V] (q : QuadraticForm K V) (hb : 1 - b ≠ 0) :
    Similar (double q b) (1 - b) := by
  refine ⟨LinearEquiv.ofInjectiveEndo (mix V b) (mix_injective hb), fun ⟨x,y⟩ => ?_⟩
  rw [double_apply, double_apply]
  change q (x - b • y) - b * q (x - y) = (1 - b) * (q x - b * q y)
  rw [sub_eq_add_neg x, sub_eq_add_neg x, QuadraticMap.map_add q x (-(b • y)), QuadraticMap.map_add q x (-y),
    q.map_neg, q.map_neg, q.map_smul, q.polar_neg_right, q.polar_neg_right,
    q.polar_smul_right, smul_eq_mul, smul_eq_mul]
  ring

theorem transfer_similar {W : Type*} [AddCommGroup W] [Module K W]
    {r : QuadraticForm K W} (e : W ≃ₗ[K] V) (he : ∀ z, q (e z) = r z)
    (h : Similar r a) : Similar q a := by
  obtain ⟨f,hf⟩ := h
  refine ⟨(e.symm.trans f).trans e, fun z => ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, he, hf, ← he, e.apply_symm_apply]

theorem double_change (h : Similar q b) (a : K) :
    ∃ e : (V × V) ≃ₗ[K] (V × V), ∀ z, double q a (e z) = double q (a * b) z := by
  obtain ⟨e,he⟩ := h
  refine ⟨(LinearEquiv.refl K V).prodCongr e, fun ⟨x,y⟩ => ?_⟩
  rw [double_apply, double_apply]
  change q x - a * q (e y) = q x - a * b * q y
  rw [he, mul_assoc]

/-- Roundness under one more binary tensor factor, including isotropic components. -/
theorem SimilarValues.doubling [FiniteDimensional K V] (h : SimilarValues q) (ha : a ≠ 0) :
    SimilarValues (double q a) := by
  rintro ⟨x, y⟩
  rw [double_apply]
  change q x - a * q y ≠ 0 → Similar (double q a) (q x - a * q y)
  intro hn
  by_cases hy : q y = 0
  · rw [hy, mul_zero, sub_zero] at hn ⊢
    exact (h x hn).doubleLift a
  by_cases hx : q x = 0
  · rw [hx, zero_sub, ← neg_mul]
    exact (swap_similar q ha).mul ((h y hy).doubleLift a)
  obtain ⟨e, he⟩ := double_change ((h y hy).div (h x hx) hx) a
  have eq : q x - a * q y = q x * (1 - a * (q y / q x)) := by field_simp
  rw [eq] at hn ⊢
  exact ((h x hx).doubleLift a).mul
    (transfer_similar e he (mix_similar q (right_ne_zero_of_mul hn)))

end
end Pfister
end QuadraticFormsAndSpinorGenera

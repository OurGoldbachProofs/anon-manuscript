import Mathlib

/-! Removing an isotropic line and its dual partner. Explicit coordinates
provide a model of the quotient of the tangent hyperplane by the line. -/

noncomputable section
open Module
open scoped Classical
namespace CondensedAnalytic.OperatorIdeals.C3
namespace Quad
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
    {B : LinearMap.BilinForm K E} {e f : E}

def plane (B : LinearMap.BilinForm K E) (e f : E) : Submodule K E :=
  LinearMap.ker (B e) ⊓ LinearMap.ker (B f)

theorem left_zero (v : plane B e f) : B e v.val = 0 := v.property.1
theorem right_zero (v : plane B e f) : B f v.val = 0 := v.property.2

theorem partner (hb : B.Nondegenerate) (he : e ≠ 0) : ∃ f, B e f = 1 := by
  have h : ∃ v : E, B e v ≠ 0 := by
    by_contra! hv
    exact he (hb.1 e hv)
  obtain ⟨v,hv⟩ := h
  exact ⟨(B e v)⁻¹ • v,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hv]⟩

def point (B : LinearMap.BilinForm K E) (e f : E) (z : K × K × plane B e f) : E :=
  z.2.2.val + z.1 • e + z.2.1 • f

theorem first_pair (he : B e e = 0) (hf : B e f = 1) (z : K × K × plane B e f) :
    B e (point B e f z) = z.2.1 := by
  simp [point,map_smul,left_zero,he,hf]

theorem second_pair (hs : B.IsSymm) (hf : B e f = 1) (z : K × K × plane B e f) :
    B f (point B e f z) = z.1 + z.2.1 * B f f := by
  simp [point,map_smul,right_zero,hs.eq f e,hf]

theorem point_bijective (hs : B.IsSymm) (he : B e e = 0) (hf : B e f = 1) :
    Function.Bijective (point B e f) := by
  constructor
  · rintro ⟨x,y,u⟩ ⟨x',y',v⟩ h
    have h₁ := congrArg (B e) h
    have h₂ := congrArg (B f) h
    simp only [first_pair he hf] at h₁
    simp only [second_pair hs hf] at h₂
    subst y'
    have hx := add_right_cancel h₂
    subst x'
    have hu : u.val = v.val := add_right_cancel (add_right_cancel h)
    rw [Subtype.ext hu]
  · intro v
    let y := B e v
    let x := B f v - y * B f f
    let u := v - y • f - x • e
    have hu : u ∈ plane B e f := by
      change B e u = 0 ∧ B f u = 0
      simp [u,x,y,he,hf,hs.eq f e]
    exact ⟨(x,y,⟨u,hu⟩),by simp [point,u]⟩

theorem plane_nondegenerate (hs : B.IsSymm) (hb : B.Nondegenerate)
    (he : B e e = 0) (hf : B e f = 1) : (B.restrict (plane B e f)).Nondegenerate := by
  have h (u : plane B e f) (hu : ∀ v, B.restrict (plane B e f) u v = 0) : u = 0 := by
    apply Submodule.coe_eq_zero.mp
    apply hb.1
    intro v
    obtain ⟨⟨x,y,w⟩,rfl⟩ := (point_bijective hs he hf).2 v
    have hh : B u.val w.val = 0 := hu w
    simp [point,hh,hs.eq u.val e,hs.eq u.val f,left_zero,right_zero]
  exact ⟨h,fun u hu => h u (fun v => ((hs.restrict _).eq u v).trans (hu v))⟩

theorem plane_dimension [Fintype K] [Fintype E]
    (hs : B.IsSymm) (he : B e e = 0) (hf : B e f = 1) :
    finrank K E = finrank K (plane B e f) + 2 := by
  have hc := Fintype.card_congr (Equiv.ofBijective _ (point_bijective hs he hf))
  rw [Fintype.card_prod,Fintype.card_prod,Module.card_eq_pow_finrank (K := K) (V := E),
    Module.card_eq_pow_finrank (K := K) (V := plane B e f)] at hc
  apply (Nat.pow_right_inj (Fintype.one_lt_card (α := K))).mp
  rw [pow_add,← hc]
  ring

theorem tangent_reduce (hs : B.IsSymm) (he : B e e = 0) (hf : B e f = 1) (v : E)
    (hv : B v e = 0) : ∃! u : plane B e f, ∃ c : K, v = u.val + c • e := by
  have hve := (hs.eq e v).trans hv
  obtain ⟨⟨x,y,u⟩,hu⟩ := (point_bijective hs he hf).2 v
  rw [← hu,first_pair he hf] at hve
  change y = 0 at hve
  subst y
  refine ⟨u,⟨x,by simpa [point] using hu.symm⟩,?_⟩
  rintro w ⟨c,hc⟩
  have hh : point B e f (c,0,w) = point B e f (x,0,u) := by rw [hu,hc]; simp [point]
  exact congrArg (fun z => z.2.2) ((point_bijective hs he hf).1 hh)

end Quad

open Quad
theorem split_isotropic {p : ℕ} [Fact p.Prime] {E : Type} [AddCommGroup E]
    [Module (ZMod p) E] [Fintype E] {B : LinearMap.BilinForm (ZMod p) E}
    (hs : B.IsSymm) (hb : B.Nondegenerate) {x : E} (hx : x ≠ 0) (hxx : B x x = 0) :
    ∃ T : Submodule (ZMod p) E, finrank (ZMod p) E = finrank (ZMod p) T + 2 ∧
      (B.restrict T).Nondegenerate ∧
      (∀ y : E, B y x = 0 → ∃! u : T, ∃ c : ZMod p, y = u.val + c • x) ∧
      ∀ u : T, B u.val x = 0 := by
  obtain ⟨f,hf⟩ := partner hb hx
  exact ⟨plane B x f,plane_dimension hs hxx hf,plane_nondegenerate hs hb hxx hf,
    tangent_reduce hs hxx hf,fun u => (hs.eq _ _).trans (left_zero u)⟩

end CondensedAnalytic.OperatorIdeals.C3

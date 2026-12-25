import CondensedAnalytic.OperatorIdeals.C4GeomSlice

/-! A deterministic hyperplane identity obtained by changing the second
vector of an ordered frame. No choice of a projective orientation is needed. -/
noncomputable section
open Finset
open scoped Classical
namespace CondensedAnalytic.OperatorIdeals.Further
variable {p : ℕ} [Fact p.Prime] {E : Type} [AddCommGroup E] [Module (ZMod p) E]

section Shear
variable [Fintype E]

lemma affine_sum (H : E →ₗ[ZMod p] ZMod p) (f : E → ℝ) (x : E) (hx : H x ≠ 0)
    (ht : ∀ y (c : ZMod p), f (y+c • x) = f y) :
    ∑ y, f y = (p:ℝ) * ∑ y, if H y = 0 then f y else 0 := by
  let g y := if H y = 0 then f y else 0
  have hg (y : E) : ∑ c : ZMod p, g (y+c • x) = f y := by
    have he (c : ZMod p) : H (y+c • x) = 0 ↔ c = -H y/H x := by
      rw [map_add,map_smul,smul_eq_mul,eq_div_iff hx,add_comm,← eq_neg_iff_add_eq_zero]
    simp only [g,ht,he,sum_ite_eq',mem_univ,ite_true]
  calc
    _ = ∑ y, ∑ c : ZMod p, g (y+c • x) := sum_congr rfl fun y _ => (hg y).symm
    _ = ∑ _c : ZMod p, ∑ y, g y := by
      rw [sum_comm]
      exact sum_congr rfl fun c _ => Equiv.sum_comp (Equiv.addRight (c • x)) g
    _ = _ := by rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]

def discount (H : E →ₗ[ZMod p] ZMod p) (x y : E) :=
  if H x = 0 then (if H y = 0 then (1:ℝ) else p+1) else 0

theorem hyperplane_sum (H : E →ₗ[ZMod p] ZMod p) (F : E → E → ℝ)
    (hs : ∀ x y, F x y = F y x) (ht : ∀ x y (c : ZMod p), F x (y+c • x) = F x y) :
    ∑ x, ∑ y, F x y = ∑ x, ∑ y, discount H x y * F x y := by
  let G x y := if H x = 0 then F x y else 0
  let J x y := if H x ≠ 0 ∧ H y = 0 then (p:ℝ)*F x y else 0
  have he (x) : ∑ y, F x y = ∑ y, G x y + ∑ y, J x y := by
    by_cases hx : H x = 0
    · simp [G,J,hx]
    simpa [G,J,hx,mul_sum,mul_ite] using affine_sum H (F x) x hx (ht x)
  calc
    _ = ∑ x, ∑ y, G x y + ∑ y, ∑ x, J x y := by
      simp_rw [he,sum_add_distrib]
      rw [sum_comm (f := J)]
    _ = _ := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      by_cases hx : H x = 0 <;> by_cases hy : H y = 0 <;>
        simp [discount,G,J,hx,hy,hs y x]
      ring
end Shear

variable {B : LinearMap.BilinForm (ZMod p) E}

def Frame (B : LinearMap.BilinForm (ZMod p) E) (x y : E) : Prop :=
  x ≠ 0 ∧ B x x = 0 ∧ B y x = 0 ∧ B y y = 0 ∧ ∀ c : ZMod p, y ≠ c • x

lemma Frame.swap (hs : B.IsSymm) {x y} (h : Frame B x y) : Frame B y x := by
  refine ⟨fun he => h.2.2.2.2 0 (by simpa using he),h.2.2.2.1,
    (hs.eq x y).trans h.2.2.1,h.2.1,?_⟩
  intro c hc
  have hn : c ≠ 0 := fun hz => h.1 (by simpa [hz] using hc)
  exact h.2.2.2.2 c⁻¹ (by rw [hc,inv_smul_smul₀ hn])

lemma Frame.shear (hs : B.IsSymm) {x y} (h : Frame B x y) (c : ZMod p) :
    Frame B x (y+c • x) := by
  obtain ⟨hx,h₁,h₂,h₃,h₄⟩ := h
  refine ⟨hx,h₁,by simp [h₁,h₂],by simp [h₁,h₂,h₃,hs.eq x y],fun a ha => ?_⟩
  exact h₄ (a-c) (by rw [sub_smul,← ha,add_sub_cancel_right])

lemma Frame.scale {x y} (h : Frame B x y) {c : ZMod p} (hc : c ≠ 0) :
    Frame B (c • x) y :=
  ⟨smul_ne_zero hc h.1,by simp [h.2.1],by simp [h.2.2.1],h.2.2.2.1,
    fun d hd => h.2.2.2.2 (d*c) (by rw [mul_smul,hd])⟩

def gated (B : LinearMap.BilinForm (ZMod p) E) (A D : E →ₗ[ZMod p] E) (x y : E) :=
  if Frame B x y then C3.mark p (B (A x) y) (B (D x) y) else 0

variable {A D : E →ₗ[ZMod p] E}

lemma gated_symm (hs : B.IsSymm) (ha : ∀ x y, B (A x) y = -B (A y) x)
    (hd : ∀ x y, B (D x) y = -B (D y) x) (x y : E) :
    gated B A D x y = gated B A D y x := by
  have h : Frame B y x ↔ Frame B x y := ⟨Frame.swap hs,Frame.swap hs⟩
  simp [gated,h,ha y x,hd y x,C3.mark]

lemma gated_shear (hs : B.IsSymm) (ha : ∀ x, B (A x) x = 0)
    (hd : ∀ x, B (D x) x = 0) (x y : E) (c : ZMod p) :
    gated B A D x (y+c • x) = gated B A D x y := by
  have h : Frame B x (y+c • x) ↔ Frame B x y :=
    ⟨fun hf => by simpa using hf.shear hs (-c),fun hf => hf.shear hs c⟩
  simp [gated,h,ha,hd]

lemma gated_scale (A D : E →ₗ[ZMod p] E) (x y : E) {c : ZMod p} (hc : c ≠ 0) :
    gated B A D (c • x) y = gated B A D x y := by
  have h : Frame B (c • x) y ↔ Frame B x y :=
    ⟨fun hf => by simpa [inv_smul_smul₀ hc] using hf.scale (inv_ne_zero hc),fun hf => hf.scale hc⟩
  simp [gated,h,C3.mark,mul_right_inj' hc]

end CondensedAnalytic.OperatorIdeals.Further

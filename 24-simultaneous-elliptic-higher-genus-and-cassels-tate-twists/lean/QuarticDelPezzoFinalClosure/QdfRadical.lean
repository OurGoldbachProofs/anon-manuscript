module
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdf

variable {K V U : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup U] [Module K U]

/-- The old form, cross map and new block in arbitrary coordinates. -/
def border (B : LinearMap.BilinForm K V) (L : V →ₗ[K] Module.Dual K U)
    (C : LinearMap.BilinForm K U) (x y : V × U) : K :=
  B x.1 y.1 + L x.1 y.2 - L y.1 x.2 + C x.2 y.2

variable (B : LinearMap.BilinForm K V) (L : V →ₗ[K] Module.Dual K U)
    (C : LinearMap.BilinForm K U)

theorem is_alt (hb : B.IsAlt) (hc : C.IsAlt) (x : V × U) :
    border B L C x x = 0 := by simp [border,hb x.1,hc x.2]

theorem equations (x : V × U) :
    (∀ y, border B L C x y = 0) ↔
      (∀ y, B x.1 y = L y x.2) ∧ L x.1 + C x.2 = 0 := by
  constructor
  · intro h
    refine ⟨fun y => ?_,LinearMap.ext fun u => ?_⟩
    · simpa [border,sub_eq_zero] using h (y,0)
    · simpa [border] using h (0,u)
  rintro ⟨h,g⟩ y
  have w : L x.1 y.2 + C x.2 y.2 = 0 := DFunLike.congr_fun g y.2
  unfold border
  rw [h,add_comm (L y.1 _),add_sub_cancel_right,w]

theorem pin (a : V) :
    (∀ y, border B L C (a,0) y = 0) ↔ a ∈ B.ker ⊓ L.ker := by
  rw [equations]
  simp only [map_zero,add_zero,Submodule.mem_inf,LinearMap.mem_ker]
  exact and_congr ⟨fun h => LinearMap.ext h,fun h y => by rw [h]; rfl⟩ Iff.rfl

/-- Exact criterion after eliminating the first block. No assumption of
independent entries in the new block. -/
def noEscape : Prop :=
  ∀ x : V, ∀ u : U, (∀ y, B x y = L y u) → L x + C u = 0 → u = 0

theorem exact_cut :
    noEscape B L C ↔ ∀ x, (∀ y, border B L C x y = 0) ↔
      x.2 = 0 ∧ x.1 ∈ B.ker ⊓ L.ker := by
  constructor
  · rintro h ⟨x,u⟩
    constructor
    · intro hz
      obtain ⟨p,q⟩ := (equations B L C _).mp hz
      have e : u = 0 := h _ _ p q
      subst u
      exact ⟨rfl,(pin B L C x).mp hz⟩
    rintro ⟨e,g⟩
    change u = 0 at e
    subst u
    exact (pin B L C x).mpr g
  intro h x u p q
  exact ((h (x,u)).mp ((equations B L C _).mpr ⟨p,q⟩)).1

/-- The unpaired residual block only needs to be tested on the common
annihilator of the cross rows if the old space is all radical. -/
theorem zero_old :
    noEscape (0 : LinearMap.BilinForm K V) L C ↔
    ∀ u, (∀ y, L y u = 0) → C u ∈ L.range → u = 0 := by
  constructor
  · rintro h u hu ⟨x,hx⟩
    apply h (-x)
    · intro y
      rw [hu]
      rfl
    rw [map_neg,hx,neg_add_cancel]
  · intro h x u e g
    exact h u (fun y => (e y).symm)
      ⟨-x,by rw [map_neg,eq_neg_of_add_eq_zero_left g,neg_neg]⟩

theorem pinned_drop [FiniteDimensional K V] {a b : V}
    (ha : a ∈ B.ker) (hb : b ∈ B.ker) (h0 : L a = 0) (h1 : L b ≠ 0)
    (h : noEscape B L C) :
    (∀ y, border B L C (a,0) y = 0) ∧
    (¬ ∀ y, border B L C (b,0) y = 0) ∧
    (∀ x, (∀ y, border B L C x y = 0) → x.2 = 0) ∧
    Module.finrank K ↥(B.ker ⊓ L.ker) < Module.finrank K B.ker := by
  have lt : B.ker ⊓ L.ker < B.ker :=
    ⟨inf_le_left,fun le => h1 ((le hb).2)⟩
  exact ⟨(pin B L C a).mpr ⟨ha,h0⟩, fun q => h1 (((pin B L C b).mp q).2),
    fun x q => (((exact_cut B L C).mp h x).mp q).1,
    Submodule.finrank_lt_finrank_of_lt lt⟩

end Qdf

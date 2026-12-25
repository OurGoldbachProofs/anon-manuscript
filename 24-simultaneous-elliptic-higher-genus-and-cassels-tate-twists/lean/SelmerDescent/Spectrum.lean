import SelmerDescent.Switching
import SelmerDescent.Cocycle

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.Spectrum
open LinearMap Switching
variable {U W : Type} [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W]
variable (B : LinearMap.BilinForm F W) (f g : U →ₗ[F] W)

def projectPair (a b : W) (f : U →ₗ[F] W) : Maps U where
  toFun x := ![B (f x) a, B (f x) b]
  map_add' x y := by funext i; fin_cases i <;> simp
  map_smul' r x := by funext i; fin_cases i <;> simp

/-- The two rows projected against a fixed evaluation plane cannot be collinear
if their union spans and every mixed diagonal vanishes. -/
theorem transverse
    (spans : ∀ a, (∀ x, B (f x) a = 0 ∧ B (g x) a = 0) → a = 0)
    (sym : ∀ a b, B a b = B b a)
    (diag : ∀ x, B (f x) (g x) = 0)
    (y : U) (ha : f y ≠ 0) (hb : g y ≠ 0) (hab : f y ≠ g y) :
    ∃ x, B (f x) (f y) * B (g x) (g y) + B (f x) (g y) * B (g x) (f y) ≠ 0 := by
  let P := projectPair B (f y) (g y) f
  let Q := projectPair B (f y) (g y) g
  have cross (x : U) : P x 1 = Q x 0 :=
    (Cocycle.symmetry (Cocycle.mixed B f g) diag x y).trans (sym (f y) (g x))
  have p : P ≠ 0 := by
    intro h
    apply ha
    apply spans
    intro x
    change P x 0 = 0 ∧ Q x 0 = 0
    rw [← cross, h]
    exact ⟨rfl,rfl⟩
  have q : Q ≠ 0 := by
    intro h
    apply hb
    apply spans
    intro x
    change P x 1 = 0 ∧ Q x 1 = 0
    rw [cross, h]
    exact ⟨rfl,rfl⟩
  have ne : P ≠ Q := by
    intro e
    apply hab
    apply sub_eq_zero.mp
    apply spans
    intro x
    simp only [map_sub, sub_eq_zero]
    change P x 0 = P x 1 ∧ Q x 0 = Q x 1
    have h := cross x
    rw [e] at h ⊢
    exact ⟨h.symm,h.symm⟩
  by_contra! h
  obtain ⟨v,hv,lines⟩ := (diagonal_iff P Q p q ne).mp h
  have nz : v 1 • f y + v 0 • g y ≠ 0 := by
    rcases (by decide : ∀ z : F, z = 0 ∨ z = 1) (v 0) with a|a <;>
      rcases (by decide : ∀ z : F, z = 0 ∨ z = 1) (v 1) with b|b
    · exact (hv (by funext i; fin_cases i <;> assumption)).elim
    · simpa [a,b] using ha
    · simpa [a,b] using hb
    · simp only [a,b,one_smul]
      have gg : g y + g y = 0 := by
        rw [← two_smul F, show (2:F) = 0 by decide,zero_smul]
      exact fun e => hab (add_right_cancel (e.trans gg.symm))
  apply nz
  apply spans
  intro x
  have van (w : V) (hw : OnLine v w) : v 1 * w 0 + v 0 * w 1 = 0 := by
    rcases hw with h'|h' <;> simp [h',mul_comm,twice]
  simp only [map_add,map_smul,smul_eq_mul]
  exact ⟨van _ (lines x).1,van _ (lines x).2⟩

variable {T : Type} [AddCommGroup T] [Module F T]

/-- The Pfaffian identities needed in four dimensions. The ambient space of
alternating matrices may be represented in any coordinates. -/
structure Data (d : U → T) (pf : T → F) : Prop where
  decomposable : ∀ x, pf (d x) = 0
  dependent : ∀ x, f x = 0 ∨ g x = 0 ∨ f x = g x → d x = 0
  atBase : ∀ m, pf m ≠ 0 → ∃ A : LinearMap.BilinForm F W,
    (∀ a b, A a b = A b a) ∧
    (∀ a, (∀ x, A (f x) a = 0 ∧ A (g x) a = 0) → a = 0) ∧
    (∀ x, pf (m + d x) = pf m + A (f x) (g x)) ∧
    (∀ x y, A (f x) (g x) = 0 → A (f y) (g y) = 0 →
      pf (m + (d x + d y)) + pf (m + d x) + pf (m + d y) + pf m =
      A (f x) (f y) * A (g x) (g y) + A (f x) (g y) * A (g x) (f y))

theorem rank_two {d : U → T} {pf : T → F} (D : Data f g d pf)
    (varies : ∃ y, d y ≠ 0) (m : T) :
    ∃ z ∈ Submodule.span F (Set.range d), m + z ≠ 0 ∧ pf (m + z) = 0 := by
  obtain ⟨y,hy⟩ := varies
  let S := Submodule.span F (Set.range d)
  have mem (x : U) : d x ∈ S := Submodule.subset_span ⟨x,rfl⟩
  by_cases hm : m ∈ S
  · refine ⟨d y - m,S.sub_mem (mem y) hm,?_⟩
    rw [add_sub_cancel]
    exact ⟨hy,D.decomposable y⟩
  by_contra! h
  have all_one (z : T) (hz : z ∈ S) : pf (m+z) = 1 := by
    have nz : m + z ≠ 0 := fun e => hm ((eq_neg_of_add_eq_zero_left e).symm ▸ S.neg_mem hz)
    exact ((by decide : ∀ v : F, v = 0 ∨ v = 1) _).resolve_left (h z hz nz)
  have base : pf m = 1 := by simpa using all_one 0 S.zero_mem
  obtain ⟨A,sym,spans,one,two⟩ := D.atBase m (by simp [base])
  have diag (x : U) : A (f x) (g x) = 0 := by
    have e := one x
    rw [all_one _ (mem x),base] at e
    exact (add_left_cancel ((add_zero (1:F)).trans e)).symm
  have indep := mt (D.dependent y) hy
  simp only [not_or] at indep
  obtain ⟨x,hx⟩ := transverse A f g spans sym diag y indep.1 indep.2.1 indep.2.2
  apply hx
  rw [← two x y (diag x) (diag y), all_one _ (S.add_mem (mem x) (mem y)),all_one _ (mem x),all_one _ (mem y),base]
  decide

end SelmerDescent.Spectrum

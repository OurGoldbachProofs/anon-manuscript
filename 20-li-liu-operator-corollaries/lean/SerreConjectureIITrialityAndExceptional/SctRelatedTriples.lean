import SerreConjectureIITrialityAndExceptional.SctPolarization

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreConjectureIITrialityAndExceptional.SymCompAlgebra

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (S : SymCompAlgebra K V)


def Related (f g h : V ≃ₗ[K] V) : Prop :=
  (∀ x, S.n (f x) = S.n x) ∧ (∀ x, S.n (g x) = S.n x) ∧
  (∀ x, S.n (h x) = S.n x) ∧ ∀ x y, f (S.mul x y) = S.mul (g x) (h y)

theorem isometry_b (f : V ≃ₗ[K] V) (hf : ∀ x, S.n (f x) = S.n x) (x y : V) :
    S.b (f x) (f y) = S.b x y := by
  have t := hf (x + y)
  rw [map_add, S.polar, S.polar, hf, hf] at t
  exact add_left_cancel t

theorem rotate (f g h : V ≃ₗ[K] V) (t : S.Related f g h) : S.Related g h f := by
  obtain ⟨hf,hg,hh,m⟩ := t
  refine ⟨hg,hh,hf,fun x y => sub_eq_zero.mp (S.regular _ ?_)⟩
  intro z
  obtain ⟨w,rfl⟩ := g.surjective z
  rw [sub_eq_add_neg, S.linear, ← neg_one_smul K (S.mul _ _), S.scale,
    S.isometry_b g hg, S.sym (S.mul (h x) (f y)), ← S.assoc, ← m, S.isometry_b f hf,
    S.assoc (w), S.sym w, S.assoc x]
  ring

theorem compose (f g h a b c : V ≃ₗ[K] V) (t : S.Related f g h) (s : S.Related a b c) :
    S.Related (a.trans f) (b.trans g) (c.trans h) := by
  refine ⟨fun x => (t.1 _).trans (s.1 x), fun x => (t.2.1 _).trans (s.2.1 x),
    fun x => (t.2.2.1 _).trans (s.2.2.1 x), fun x y => ?_⟩
  simp only [LinearEquiv.trans_apply, s.2.2.2, t.2.2.2]

end SerreConjectureIITrialityAndExceptional.SymCompAlgebra

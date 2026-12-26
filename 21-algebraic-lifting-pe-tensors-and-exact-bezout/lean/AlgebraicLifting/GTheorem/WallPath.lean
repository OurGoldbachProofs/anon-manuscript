import AlgebraicLifting.GTheorem.WallRestriction

/-! Induction over simple facets and the change at a circuit. The geometric hypotheses do not prescribe inertia or the rank change. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.GTheorem.McMullen
open Module Finset Filter Topology Function QuadraticMap
open scoped Classical Pointwise

variable {m n k d : ℕ} {D : Faces} {Q R : SquareForm n} {U V : Levels n m}
    {K : Submodule ℝ (E n)}

/-- A regular point or the limiting form after rescaling a new direction.
Only the old full pairing is tested at a rescaled endpoint. -/
def Controlled (D : Faces) (d : ℕ) (Q : SquareForm n) (K : Submodule ℝ (E n)) :=
  Restricts D d Q K ∨
    ∃ (P : SquareForm n) (W : Submodule ℝ (E n)) (l : E n →ₗ[ℝ] ℝ) (a : ℝ),
      Restricts D d P W ∧ a ≠ 0 ∧ (∀ x, Q x = P x + a * (l x)^2) ∧
      (∃ w ∈ W, l w ≠ 0) ∧ K = W ⊓ LinearMap.ker l

theorem Controlled.radical (h : Controlled D d Q K)
    (ih : ∀ m < d, ∀ A, D m A → A.sign) : Q.radical = K := by
  rcases h with h|⟨P,W,l,a,hp,ha,he,hw,rfl⟩
  · exact h.radical ih
  rw [← hp.radical ih] at hw ⊢
  exact extra_radical ha he hw

def Piece (D : Faces) (d : ℕ) (Q R : SquareForm n) : Prop :=
  Q = R ∨ ∃ (P : unitInterval → SquareForm n) (K : Submodule ℝ (E n)),
    P 0 = Q ∧ P 1 = R ∧ Continuous (fun tx : unitInterval × E n => P tx.1 tx.2) ∧
    ∀ t, Controlled D d (P t) K

theorem Piece.regular (h : Piece D d Q R)
    (ih : ∀ m < d, ∀ A, D m A → A.sign) : Regular Q R := by
  rcases h with rfl|⟨P,K,h₀,h₁,hc,ht⟩
  · refine ⟨fun _ => Q,rfl,rfl,?_,fun _ => rfl⟩
    have hc : Continuous (fun x : E n => Q x) := by
      have hm := Q.exists_companion
      obtain ⟨B,hB⟩ := hm
      have hv (x : E n) : Q x = (2:ℝ)⁻¹ * B x x := by
        have e := hB x x
        rw [← two_smul ℝ x,Q.map_smul,smul_eq_mul] at e
        linarith
      simp_rw [hv]
      fun_prop
    exact hc.comp continuous_snd
  refine ⟨P,h₀,h₁,hc,fun t => ?_⟩
  unfold nullity
  rw [(ht t).radical ih,(ht 0).radical ih]

def Change (k : ℕ) (U V : Levels n m) : Prop :=
  ∃ r ≤ k, Extra k r U.1 V.1 ∧
    ((r = k ∧ U.2 = V.2) ∨ (r < k ∧ Extra k r U.2 V.2))

theorem Change.gain (h : Change k U V) : Gain k U V := by
  obtain ⟨r,hr,h₁,h₂⟩ := h
  exact ⟨r,hr,h₁.adds,h₂.imp_right fun h => ⟨h.1,h.2.adds⟩⟩

def Transition (D : Faces) (d k : ℕ) (U V : Levels n m) : Prop :=
  (Piece D d U.1 V.1 ∧ Piece D d U.2 V.2) ∨ Change k U V ∨ Change k V U

theorem Transition.move (h : Transition D d k U V)
    (ih : ∀ m < d, ∀ A, D m A → A.sign) : Move k U V := by
  rcases h with ⟨h₁,h₂⟩|h|h
  · exact Or.inl ⟨h₁.regular ih,h₂.regular ih⟩
  · exact Or.inr (Or.inl h.gain)
  exact Or.inr (Or.inr h.gain)

theorem to_moves (h : Relation.ReflTransGen (Transition D d k) U V)
    (ih : ∀ m < d, ∀ A, D m A → A.sign) : Relation.ReflTransGen (Move k) U V := by
  induction h with
  | refl => exact .refl
  | tail _ h prev => exact prev.tail (h.move ih)

/-- At middle degree the pairing has no support factors, so its kernel
is the annihilator by definition. In lower degrees it must be tested. -/
def ClosedUnderFacets (D : Faces) : Prop :=
  ∀ d A, D d A → ∃ k, 2*k ≤ d ∧
    Relation.ReflTransGen (Transition D d k) 0 A.levels ∧
    ((2*k = d ∧ (diagonal A.B).radical = A.topKernel) ∨
      Restricts D d (diagonal A.B) A.topKernel)

theorem ClosedUnderFacets.sign (h : ClosedUnderFacets D) (d : ℕ) :
    ∀ A, D d A → A.sign := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro A ha
    obtain ⟨k,_,hp,hr⟩ := h d A ha
    exact A.of_matched (flip_inertia (to_moves hp ih)) (hr.elim And.right fun h => h.radical ih)

end AlgebraicLifting.GTheorem.McMullen

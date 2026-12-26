import AlgebraicLifting.GTheorem.PrimitiveIndex

/-! Both levels carry the same sign. A flip of order r changes the upper level for r ≤ k, and the lower one for r < k. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.GTheorem.McMullen
open Module Finset Filter Topology Function QuadraticMap
open scoped Classical Pointwise

variable {m n k : ℕ}

abbrev Levels (n m : ℕ) := SquareForm n × SquareForm m

def Regular (Q R : SquareForm n) :=
  ∃ P : unitInterval → SquareForm n, P 0 = Q ∧ P 1 = R ∧
    Continuous (fun tx : unitInterval × E n => P tx.1 tx.2) ∧
    ∀ t, nullity (P t) = nullity (P 0)

theorem Regular.index {Q R : SquareForm n} (h : Regular Q R) : sigNeg Q = sigNeg R := by
  obtain ⟨P,rfl,rfl,hc,hr⟩ := h
  exact inertia_segment P hc hr

/-- The current degree k is signed by (-1)^k on both levels. -/
def Adds (k r : ℕ) (Q R : SquareForm n) : Prop :=
  ∃ (l : E n →ₗ[ℝ] ℝ) (a : ℝ), 0 < a ∧
    (∀ x, R x = Q x + ((-1:ℝ)^(k-r) * a) * (l x)^2) ∧ nullity Q = nullity R + 1

theorem Adds.index {r : ℕ} {Q R : SquareForm n} (h : Adds k r Q R) :
    sigNeg R = sigNeg Q + if (-1:ℝ)^(k-r) < 0 then 1 else 0 := by
  obtain ⟨l,a,ha,hq,hr⟩ := h
  have h : (-1:ℝ)^(k-r)*a < 0 ↔ (-1:ℝ)^(k-r) < 0 := by
    simpa only [zero_mul] using (mul_lt_mul_iff_left₀ ha :
      (-1:ℝ)^(k-r)*a < 0*a ↔ (-1:ℝ)^(k-r) < 0)
  simp only [inertia_jump l hq hr,h]

/-- A forward change of the two full forms. Changes of higher order can
be treated as regular segments if their ranks stay constant. -/
def Gain (k : ℕ) (U V : Levels n m) : Prop :=
  ∃ r ≤ k, Adds k r U.1 V.1 ∧
    ((r = k ∧ U.2 = V.2) ∨ (r < k ∧ Adds k r U.2 V.2))

def Move (k : ℕ) (U V : Levels n m) : Prop :=
  (Regular U.1 V.1 ∧ Regular U.2 V.2) ∨ Gain k U V ∨ Gain k V U

def Matched (U : Levels n m) := sigNeg U.1 = sigNeg U.2

theorem Gain.match_iff {U V : Levels n m} (h : Gain k U V) : Matched U ↔ Matched V := by
  obtain ⟨r,_,h₁,h₂⟩ := h
  unfold Matched
  rw [h₁.index]
  rcases h₂ with ⟨rfl,h₂⟩|⟨_,h₂⟩
  · norm_num [h₂]
  rw [h₂.index,add_left_inj]

theorem Move.match_iff {U V : Levels n m} (h : Move k U V) : Matched U ↔ Matched V := by
  rcases h with ⟨h₁,h₂⟩|h|h
  · unfold Matched
    rw [h₁.index,h₂.index]
  · exact h.match_iff
  exact h.match_iff.symm

theorem index_empty (Q : SquareForm n) (h : Q = 0) : sigNeg Q = 0 := by
  obtain ⟨V,he,hp⟩ := exists_finrank_eq_sigNeg_and_negDef Q
  have hv : V = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hn
    have hi := hp ⟨x,hx⟩ (fun he => hn (congrArg (fun x : V => x.val) he))
    change 0 < -Q x at hi
    rw [h,zero_apply,neg_zero] at hi
    exact lt_irrefl _ hi
  rw [← he,hv,finrank_bot]

theorem flip_inertia {U : Levels n m} (h : Relation.ReflTransGen (Move k) 0 U) :
    Matched U := by
  induction h with
  | refl =>
    exact (index_empty _ rfl).trans (index_empty _ rfl).symm
  | tail _ h ih => exact h.match_iff.mp ih

end AlgebraicLifting.GTheorem.McMullen

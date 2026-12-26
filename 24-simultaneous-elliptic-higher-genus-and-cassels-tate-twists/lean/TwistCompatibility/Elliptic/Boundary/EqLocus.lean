import TwistCompatibility.Elliptic.Boundary.EqSupport

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary.EqNine
open Matrix
open TwistCompatibility.Upstream.Frequency (Args Col)
open TwistCompatibility.Upstream.Graph (Data V quadric)
open Ports (Supported Locus Normal)
open scoped Classical

variable {K : Type} [Field K] [CharP K 2] {k n b a : ℕ} {D : Data K k}
  {S : Finset (Fin k)} (L : Order D S n b) (P : Ports K a) (f : Fin k → K)
  (hn : Normal D) (p : Col K a)

omit [CharP K 2] [Field K] in
theorem pair_coordinates (x : V K) : ![x 0,x 1] = x := by
  ext i
  fin_cases i <;> rfl

omit [CharP K 2] in
theorem pair_ne (x : V K) : x ≠ 0 ↔ x 0 ≠ 0 ∨ x 1 ≠ 0 := by
  simp [ne_eq,funext_iff,Fin.forall_fin_two]
  tauto

namespace Order

def localCondition (v : Fin k → V K) (i : Fin k) : Prop :=
  quadric (D.s i) (D.e i) (D.C i (v i)) (D.C i (P.input D f p v i)) = 0 ∧
    (D.e i = 0 → P.input D f p v i ≠ 0)

theorem upper_iff {v : Fin k → V K} (hv : Supported S v) (x : Fin n) :
    let Q := L.problem P f hn p
    localCondition (D := D) P f p v (L.i x) ↔
      localForm Q.D (Q.upper x) (L.X v 0 x) (L.X v 1 x)
        (Q.input (L.X v 0) (L.Y v 0) Q.tx x) (Q.input (L.X v 1) (L.Y v 1) Q.ty x) = 0 := by
  intro Q
  have ht : D.e (L.i x) = 1 := L.hi x
  have h : localCondition (D := D) P f p v (L.i x) ↔
      localForm D (L.i x) (v (L.i x) 0) (v (L.i x) 1)
        (P.input D f p v (L.i x) 0) (P.input D f p v (L.i x) 1) = 0 := by
    simp [localCondition,localForm,pair_coordinates,ht]
  rw [h,L.upper_input P f p hv,L.upper_input P f p hv]
  rfl

omit [CharP K 2] in
theorem lower_iff {v : Fin k → V K} (hv : Supported S v) (y : Fin b) :
    localCondition (D := D) P f p v (L.j y) ↔
      (L.problem P f hn p).bottom (L.encode v) y := by
  have ht : D.e (L.j y) = 0 := L.hj y
  have h : localCondition (D := D) P f p v (L.j y) ↔
      (P.input D f p v (L.j y) 0 ≠ 0 ∨ P.input D f p v (L.j y) 1 ≠ 0) ∧
      localForm D (L.j y) (v (L.j y) 0) (v (L.j y) 1)
        (P.input D f p v (L.j y) 0) (P.input D f p v (L.j y) 1) = 0 := by
    rw [localCondition,localForm,pair_coordinates,pair_coordinates,← pair_ne]
    simp [ht,and_comm]
  rw [h,L.lower_input P f hn p hv,L.lower_input P f hn p hv]
  rfl

theorem locus_iff {v : Fin k → V K} (hv : Supported S v) :
    P.Locus D f S p v ↔ (L.problem P f hn p).solutions (L.encode v) := by
  have hl : (∀ i ∈ S, localCondition (D := D) P f p v i) ↔
      (∀ x, localCondition (D := D) P f p v (L.i x)) ∧
      (∀ y, localCondition (D := D) P f p v (L.j y)) := by
    constructor
    · intro h
      exact ⟨fun x => h _ (L.e (.inl x)).property,fun y => h _ (L.e (.inr y)).property⟩
    · rintro ⟨h₁,h₂⟩ i hi
      change localCondition (D := D) P f p v (⟨i,hi⟩ : ↥S)
      obtain ⟨j|j,hj⟩ := L.e.surjective ⟨i,hi⟩
      · rw [← hj]; exact h₁ j
      · rw [← hj]; exact h₂ j
  change Supported S v ∧ P.output D f p v ∧ (∀ i ∈ S, localCondition (D := D) P f p v i) ↔ _
  have ho := L.output_eq P f hn p hv
  have hu := L.upper_iff P f hn p hv
  dsimp only at ho hu
  rw [and_iff_right hv,ho,hl]
  simp only [hu,L.lower_iff P f hn p hv,and_assoc]
  rfl

def locusEquiv :
    {v // P.Locus D f S p v} ≃ {z // (L.problem P f hn p).solutions z} where
  toFun v := ⟨L.encode v.val,(L.locus_iff P f hn p v.property.1).mp v.property⟩
  invFun z := ⟨L.decode z.val,(L.locus_iff P f hn p (L.supported _)).mpr
    (by rw [L.extract]; exact z.property)⟩
  left_inv v := Subtype.ext (L.reconstruct _ v.property.1)
  right_inv z := Subtype.ext (L.extract _)

end Order

variable [Fintype K]

include hn in
/-- Formula (9) on precisely the two-output support locus, without assuming
the rows independent, the boundary regular, or the support nonempty. -/
theorem fixed_output (he : ∀ i, D.e i = 0 ∨ D.e i = 1) (S : Finset (Fin k)) :
    Nat.card {v // P.Locus D f S p v} ≤
      bound S.card S.card * Fintype.card K ^ (S.card - (tests D f S).rank) := by
  obtain ⟨n,b,⟨O⟩⟩ := order_exists D S he
  have hsize : n+b = S.card := by simpa using Fintype.card_congr O.e
  have hbound : bound n b ≤ bound S.card S.card := by
    have h₁ : n ≤ S.card := by omega
    have h₂ : b ≤ S.card := by omega
    unfold bound constant frequencyCost chartCost
    gcongr
    omega
  rw [Nat.card_congr (O.locusEquiv P f hn p)]
  refine (O.problem P f hn p).eq9.trans ?_
  rw [hsize,O.rank_eq]
  exact Nat.mul_le_mul_right _ hbound

end TwistCompatibility.Elliptic.Boundary.EqNine

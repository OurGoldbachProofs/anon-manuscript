import TwistCompatibility.Elliptic.Boundary.EqBezout

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary.EqNine
open Matrix Module Tangent
open scoped Classical
open MvPolynomial (C X eval)
open TwistCompatibility.Upstream.Frequency

variable {K : Type} [Field K] {n m g l r v D k : ℕ}

abbrev Minor (v r : ℕ) := (Fin (r+1) → Fin v) × (Fin (r+1) → Fin v)

def minors (A : Matrix (Fin v) (Fin v) (Poly K n)) (r : ℕ) (ij : Minor v r) :=
  (A.submatrix ij.1 ij.2).det

theorem minor_zero (A : Matrix (Fin v) (Fin v) (Poly K n)) (s : Col K n)
    (hr : (A.map (eval s)).rank = r) (ij : Minor v r) : eval s (minors A r ij) = 0 := by
  rw [minors,RingHom.map_det,RingHom.mapMatrix_apply,← submatrix_map]
  by_contra h
  have he := (A.map (eval s)).rank_submatrix_le ij.1 ij.2
  rw [rank_of_det_ne_zero h,Fintype.card_fin,hr] at he
  omega

theorem minor_degree (A : Matrix (Fin v) (Fin v) (Poly K n)) (r : ℕ)
    (ha : ∀ i j, (A i j).totalDegree ≤ D) (ij : Minor v r) :
    (minors A r ij).totalDegree ≤ (r+1)*D := by
  open MvPolynomial in
    rw [minors,Matrix.det_apply']
    apply totalDegree_finsetSum_le
    intro π _
    apply (totalDegree_mul _ _).trans
    rw [← map_intCast (MvPolynomial.C : K →+* Poly K n),totalDegree_C,zero_add]
    apply (totalDegree_finsetProd _ _).trans
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => ha (ij.1 (π i)) (ij.2 i)

variable [Fintype K]

/-- Apply the isolated-point argument directly to the Jacobian of the
(r+1)-minors of the compressed form. -/
theorem tangent_bound {S : Type} [Fintype S] (A : Matrix (Fin v) (Fin v) (Poly K n))
    (ha : ∀ i j, (A i j).totalDegree ≤ D) (x : S → Col K n) (hi : Function.Injective x)
    (hr : ∀ s, (A.map (eval (x s))).rank = r)
    (hj : ∀ s, n-k ≤ (jacobian A (x s) r).rank) :
    Fintype.card S ≤ Jacobian.factor n (n-k) ((r+1)*D) (Fintype.card (Minor v r)) *
      Fintype.card K ^ k := by
  refine (Jacobian.count (minors A r) (minor_degree A r ha) (Nat.sub_le n k) x hi
    (fun s => minor_zero A _ (hr s)) hj).trans ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) (by omega))

variable [CharP K 2]

/-- Every kernel chart from the frequency calculation has the prescribed
count for t. The total degree D of its cleared phase controls the constant. -/
theorem chart_parameters (G : Matrix (Fin n) (Fin n) (Poly K n))
    (L DP : Matrix (Fin l) (Fin n) (Poly K n))
    (R : Matrix (Fin l) (Fin m) (Poly K n)) (DJ : Matrix (Fin m) (Fin n) (Poly K n))
    (Y : Matrix (Fin g) (Fin n) K) (t : Col K n) :
    let B := lower DP R DJ
    let T := fromRows (Y.map C) B
    let γ := Y.rank
    let d := restrictedRank Y (B.map (eval t))
    let v := finrank K (LinearMap.ker (T.map (eval t)).mulVecLin)
    ∃ (Z : Matrix (Fin n) (Fin v) (Poly K n)) (Δ : Poly K n), eval t Δ ≠ 0 ∧
      let A := compressed G L DP X Z
      ∀ (r D : ℕ), (∀ i j, (A i j).totalDegree ≤ D) →
        Fintype.card {s : Col K n // eval s Δ ≠ 0 ∧
          (T.map (eval s)).rank = (T.map (eval t)).rank ∧ (A.map (eval s)).rank = r} ≤
        Jacobian.factor n (n-(γ+d+r)) ((r+1)*D) (Fintype.card (Minor v r)) *
          Fintype.card K ^ (γ+d+r) := by
  intro B T γ d v
  obtain ⟨Z,Δ,hΔ,h⟩ := frequency_chart G L DP R DJ Y t
  refine ⟨Z,Δ,hΔ,?_⟩
  intro A r D hD
  refine tangent_bound A hD Subtype.val Subtype.val_injective
    (fun s => s.property.2.2) ?_
  intro s
  have e : n-γ-d-(A.map (eval s.val)).rank ≤
      (jacobian A s.val (A.map (eval s.val)).rank).rank :=
    (h s.val s.property.1 s.property.2.1).2.2.1
  rw [show (A.map (eval s.val)).rank = r from s.property.2.2,Nat.sub_sub,Nat.sub_sub,← add_assoc] at e
  exact e

end TwistCompatibility.Elliptic.Boundary.EqNine

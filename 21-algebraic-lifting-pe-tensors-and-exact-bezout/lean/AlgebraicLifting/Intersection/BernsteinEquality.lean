import AlgebraicLifting.Intersection.GradedSaturation
import AlgebraicLifting.Intersection.FaceFinite
import AlgebraicLifting.Intersection.FaceSimple
import AlgebraicLifting.Intersection.SpecializationRank
import AlgebraicLifting.Intersection.MultiplicityBKK

/-! # Bernstein's equality theorem in arbitrary characteristic

The auxiliary simplex degree is fixed after saturation and before taking
mixed differences. This order lets the ordinary lattice-volume limit
apply even to lower-dimensional summands. -/
noncomputable section
namespace AlgebraicLifting.Intersection
open MixedVolume MvPolynomial Finset

variable {ι K : Type} [Fintype ι] [Field K] [IsAlgClosed K]
    {P : ι → MixedVolume.Poly ι} {f : ι → MvPolynomial ι K}

open AlgebraicLifting.Intersection.Graded in
theorem bernstein_lower (hs : ∀ i, f i ∈ MixedVolume.slice K (P i).body)
    (hc : BernsteinCondition P f) (Z : Finset (ι → K)) (hz : ∀ x, x ∈ Z ↔ TorusZero f x) :
    mixedVolume (fun i => (P i).body) ≤ ((∑ x ∈ Z, multiplicity f x : ℕ) : ℝ) := by
  classical
  obtain ⟨k,a,ha⟩ := saturated hs hc
  let B := blockPoly (fun _ : ι => ()) (fun _ => k)
  have hB : IsCompact B := blockPoly_compact _ _
  have hb : B ⊆ Set.Ici 0 := fun _ hx => hx.1
  have h0 : ∃ x, embed x ∈ B := by
    refine ⟨0, ?_⟩
    rw [show embed (0 : ι → ℕ) = 0 by ext; simp [embed]]
    exact zero_mem_blockPoly _ _
  let D : Family ι K := fun n => J P f (grade k n)
  have hd (n) : D n ≤ ⨆ i, if 0 < n i then
      (space K P B (n-step i)).map (LinearMap.mulLeft K (f i)) else ⊥ := by
    simp only [D, J, relations, grade_some, grade_sub, piece_grade, B]
    exact le_rfl
  obtain ⟨c, h⟩ := hilbert_lower hB hb f hs D hd
  apply mv_le_of_diff P B hB h0 (a+c)
  intro n hn
  apply (h n (le_add_self.trans hn)).trans
  apply Nat.cast_le.mpr
  let m := n + ∑ i : ι, step i
  have hm : a ≤ m := le_self_add.trans (hn.trans le_self_add)
  have hu := slice_dimension Z hz (fun x hx => hc.isolated hs ((hz x).mp hx))
    (grade k m) (ha m hm) (relations_le (P := wide P) (e := some) (f := f) hs _)
  rw [W, piece_grade] at hu
  exact hu

/-- The complete torus intersection, counted by lengths of local algebras. -/
theorem bernsteinEquality (P : ι → MixedVolume.Poly ι) (f : ι → MvPolynomial ι K)
    (hs : ∀ i, f i ∈ MixedVolume.slice K (P i).body)
    (hc : BernsteinCondition P f) (Z : Finset (ι → K)) (hz : ∀ x, x ∈ Z ↔ TorusZero f x) :
    ((∑ x ∈ Z, multiplicity f x : ℕ) : ℝ) = mixedVolume (fun i => (P i).body) := by
  exact le_antisymm (torusMultiplicityBKK P f hs Z
    (fun x hx => hc.isolated hs ((hz x).mp hx)) (fun x hx => ((hz x).mp hx).1))
    (bernstein_lower hs hc Z hz)

/-- No finiteness, smoothness or isolation assumption is required. -/
theorem bernstein (P : ι → MixedVolume.Poly ι) (f : ι → MvPolynomial ι K)
    (hs : ∀ i, f i ∈ MixedVolume.slice K (P i).body)
    (hc : BernsteinCondition P f) :
    ∃ Z : Finset (ι → K), (∀ x, x ∈ Z ↔ TorusZero f x) ∧
      (∀ x ∈ Z, IsIsolatedZero f x) ∧
      ((∑ x ∈ Z, multiplicity f x : ℕ) : ℝ) = mixedVolume (fun i => (P i).body) := by
  classical
  let Z := (hc.finite hs).toFinset
  have hz (x) : x ∈ Z ↔ TorusZero f x := Set.Finite.mem_toFinset _
  exact ⟨Z,hz,fun x hx => hc.isolated hs ((hz x).mp hx),bernsteinEquality P f hs hc Z hz⟩

theorem bernsteinSimple [DecidableEq ι] (P : ι → MixedVolume.Poly ι)
    (f : ι → MvPolynomial ι K) (hs : ∀ i, f i ∈ MixedVolume.slice K (P i).body)
    (hc : BernsteinCondition P f)
    (hj : ∀ x, TorusZero f x →
      (Matrix.of fun i j => eval x (pderiv j (f i))).det ≠ 0) :
    ∃ Z : Finset (ι → K), (∀ x, x ∈ Z ↔ TorusZero f x) ∧
      (Z.card : ℝ) = mixedVolume (fun i => (P i).body) := by
  obtain ⟨Z,hz,_,he⟩ := bernstein P f hs hc
  rw [simple_sum_eq_card f Z (fun x hx => ((hz x).mp hx).2)
    (fun x hx => hj x ((hz x).mp hx))] at he
  exact ⟨Z,hz,he⟩

end AlgebraicLifting.Intersection

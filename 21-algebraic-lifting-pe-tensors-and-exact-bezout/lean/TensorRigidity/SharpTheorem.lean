import TensorRigidity.SharpExtract
import TensorRigidity.SharpChart
import TensorRigidity.SharpCount

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace TensorRigidity.Sharp

open Matrix Finset

open Pencil Minor Chart Separate
open scoped Classical

variable {K ι J : Type} [Field K] [Fintype ι] [Fintype J] [DecidableEq J]

omit [Fintype ι] [Fintype J] in
theorem peel_at (j : J) (M : Matrix ι (J → ι) K) (i : ι) (v : J → ι) :
    peel j M i (Equiv.piSplitAt j (fun _ => ι) v) = M i v := by
  let a := Equiv.piSplitAt j (fun _ => ι)
  change M i (a.symm (a v)) = _
  rw [Equiv.symm_apply_apply]

theorem peel_product (j : J) (M : Matrix ι (J → ι) K) {s : ℕ}
    (D : Matrix (ι × ({k : J // k ≠ j} → ι)) (Fin s) K) :
    M * D.submatrix (Equiv.piSplitAt j (fun _ => ι)) id = peel j M * D := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  apply Fintype.sum_equiv (Equiv.piSplitAt j (fun _ => ι))
  intro w
  rw [peel_at]

omit [Fintype J] in
theorem peel_left (j : J) (M : Matrix ι (J → ι) K) (A : Matrix ι ι K)
    (h : A * peel j M = peel j M) : A * M = M := by
  ext i v
  have e := congrArg (fun N => N i (Equiv.piSplitAt j (fun _ => ι) v)) h
  simpa only [Matrix.mul_apply, peel_at] using e

variable [Fintype K] {p e : ℕ} [ExpChar K p]

/-- Interpolation on a chart and the differential column argument give one
power of the alphabet dimension per unit of rank, uniformly in the order. -/
theorem stratum_sharp (K : Type) [Field K] [Fintype K] [ExpChar K p]
    (hp : p.Prime) (he : 0 < e) : StratumBound K p e := by
  intro ι J _ _ _ j hd U B hf hs E _ y hy hn s b u hu hr hb
  let _ : Nonempty J := ⟨j⟩
  let Y := fun t i => y i t
  let M := fun t => U (Y t) + B
  let g := (iterateFrobeniusEquiv K p e).symm
  have hn' (t) : (fun i => g (y i t)) ≠ 0 := by
    intro h
    exact hn t (funext fun i => g.injective ((congrFun h i).trans (map_zero g).symm))
  have ha (i k) : (fun t => peel j (M t) i k) ∈ stage y := by
    unfold M
    simp only [map_add]
    exact affine_coordinates ((peel j).comp U) (peel j B) Y i k
  obtain ⟨S,P,D,v,hS,hfull,hP,hD,hv⟩ :=
    extract y hy g hn' (fun t => peel j (M t)) ha u hu
      (fun t => (peel_rank j _).trans (hr t)) hb
      (fun t => hs (Y t) j) (tailMonomial j)
      (fun t => peel_form j _ _ (hf (Y t)) hd)
  let D' := D.submatrix (Equiv.piSplitAt j (fun _ => ι)) id
  have hP' (t : S) : P * (M t * D') = 1 := by
    rw [show M t * D' = _ from peel_product j (M t) D]
    exact hP _ t.property
  have hD' (t : S) : M t * D' * P * M t = M t := by
    rw [show M t * D' = _ from peel_product j (M t) D]
    exact peel_left j _ _ (hD _ t.property)
  let R := MvPolynomial (Option (J → ι)) K
  let F := FractionRing R
  let _ : Infinite F := Infinite.of_injective _ (IsFractionRing.injective R F)
  let _ : ExpChar F p := expChar_of_injective_algebraMap (algebraMap K F).injective p
  obtain ⟨δ,c,hc⟩ := generic_column K (J → ι) F
  have hcount := chart_rational hp he hd U B hf hs δ c hc (fun i (t : S) => y i t)
    (powerBound K s b) hfull D' P v hP' hD' (fun t => hv _ t.property)
  rw [Fintype.card_coe] at hcount
  exact hS.trans (Nat.mul_le_mul_right _ hcount)

theorem affine_bound (hp : p.Prime) (he : 0 < e) (j : J)
    (hd : Fintype.card (Option J) = p ^ e)
    (U : (ι → K) →ₗ[K] Matrix ι (J → ι) K) (B : Matrix ι (J → ι) K)
    (hf : ∀ y, HasForm (U y + B) y) (hs : ∀ y, CommonSupport (U y + B)) (r : ℕ)
    (hn : 0 < Fintype.card ι) :
    Nat.card {y // (U y + B).rank ≤ r} ≤ sharpFactor K r * (Fintype.card ι) ^ r :=
  affine_sharp_positive (stratum_sharp K hp he) j hd U B hf hs r hn

theorem list_bound (hp : p.Prime) (he : 0 < e) (j : J)
    (hd : Fintype.card (Option J) = p ^ e)
    (T : (ι → K) →ₗ[K] Matrix ι (J → ι) K) (hf : ∀ y, HasForm (T y) y)
    (hs : ∀ y, TransitiveSlots (T y)) (D : Matrix ι (J → ι) K) (r : ℕ)
    (hn : 0 < Fintype.card ι) :
    Nat.card {y // (T y - D).rank ≤ r} ≤
      (Fintype.card K ^ r * sharpFactor K r) * (Fintype.card ι) ^ r :=
  all_centers_sharp_positive (stratum_sharp K hp he) j hd T hf hs D r hn

end TensorRigidity.Sharp

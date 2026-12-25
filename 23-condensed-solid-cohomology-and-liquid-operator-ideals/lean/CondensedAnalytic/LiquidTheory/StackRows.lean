import CondensedAnalytic.LiquidTheory.BlockRates

/-! Unconditional assembly of rank-one rows by a single pairing
bijection. Evaluation always uses the same sum in operator norm. -/
noncomputable section
open Module Finset Filter
open scoped ENNReal Topology
namespace CondensedAnalytic.LiquidTheory.Mixed
variable {p q : ℝ≥0∞} {n m : ℕ}
open Approx Spectrum

lemma moment_sum {r : ℝ} {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hr : 0 < r) (hu : r < 1) (hs : Moment x r) : Summable x := by
  have hc : 0 ≤ (∑' i, x i ^ r) ^ r⁻¹ :=
    Real.rpow_nonneg (tsum_nonneg fun i => Real.rpow_nonneg (hx i) r) _
  exact (summable_transfer (hs.weak hx hr) hx (poly_sum hc hr hu) (poly_nonneg hc _)).1

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : ℕ → ℕ → E →L[ℝ] ℝ} {y : ℕ → ℕ → F}
  {r : ℝ} {R : ℕ → ℝ}

omit [NormedSpace ℝ F] in
theorem stacked_moment (hs : Summable R)
    (hx : ∀ j, Moment (size (x j) (y j)) r ∧ ∑' i, size (x j) (y j) i ^ r ≤ R j) :
    Moment (size (flatten x) (flatten y)) r ∧
    ∑' i, size (flatten x) (flatten y) i ^ r ≤ ∑' j, R j := by
  let g := fun z : ℕ × ℕ => size (x z.1) (y z.1) z.2 ^ r
  let f := fun j => ∑' i, g (j,i)
  have hf : Summable f := Summable.of_nonneg_of_le
    (fun j => tsum_nonneg fun i => Real.rpow_nonneg (size_nn _ _ _) _) (fun j => (hx j).2) hs
  have h : Summable g := (summable_prod_of_nonneg
    (fun z => Real.rpow_nonneg (size_nn (x z.1) (y z.1) z.2) r)).mpr ⟨fun j => (hx j).1,hf⟩
  refine ⟨(Nat.pairEquiv.symm.summable_iff (f := g)).mpr h,?_⟩
  have he := Nat.pairEquiv.symm.tsum_eq g
  rw [h.tsum_prod] at he
  exact he.le.trans (hf.tsum_le_tsum (fun i => (hx i).2) hs)

theorem stack [CompleteSpace F] {U : ℕ → E →L[ℝ] F}
    (hr : 0 < r) (hu : r < 1) (hs : Summable R)
    (hx : ∀ j, Moment (size (x j) (y j)) r ∧ ∑' i, size (x j) (y j) i ^ r ≤ R j)
    (he : ∀ j, HasSum (atoms (x j) (y j)) (U j)) :
    ∃ T, HasSum U T ∧ HasSum (atoms (flatten x) (flatten y)) T ∧
      Moment (size (flatten x) (flatten y)) r ∧
      ∑' i, size (flatten x) (flatten y) i ^ r ≤ ∑' j, R j := by
  obtain ⟨hw,hb⟩ := stacked_moment hs hx
  have h := moment_sum (size_nn _ _) hr hu hw
  have ha : Summable (atoms (flatten x) (flatten y)) :=
    h.of_norm_bounded fun _ => (atom_norm _ _ _).le
  refine ⟨_,?_,ha.hasSum,hw,hb⟩
  apply (Nat.pairEquiv.hasSum_iff.mpr ha.hasSum).prod_fiberwise
  intro j
  apply (he j).congr_fun
  intro i
  simp only [Function.comp_apply,atoms,flatten_pair]

end
end CondensedAnalytic.LiquidTheory.Mixed

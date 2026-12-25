import TwistCompatibility.Elliptic.Instances.Exchange
import TwistCompatibility.Elliptic.Instances.Response

noncomputable section
namespace TwistCompatibility.Elliptic.Descent
open Module
open TwistCompatibility.Genus2.Curves (matrix nullity_eq)

def correctedKernel (c : Curve) (l z : ℕ) :=
  LinearMap.ker (matrix (dim c) (correctedRows c l z ++ rows c l z)).mulVecLin

theorem corrected_eq {c : Curve} (hc : c ∈ examples ++ [starA,starB]) {l z : ℕ}
    (hl : l ∈ labels) (hz : z ∈ choices c) :
    correctedKernel c l z = solutions c l z := by
  have hh := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp corrected_certificate c hc) l hl) z hz
  simp only [forcedCheck,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,decide_eq_true_eq] at hh
  apply Submodule.eq_of_le_of_finrank_eq
  · intro v hv
    rw [solutions,rows_zero]
    rw [correctedKernel,rows_zero] at hv
    exact fun x hx => hv x (List.mem_append.mpr (Or.inr hx))
  · have hv : valid c = true := by
      rcases List.mem_append.mp hc with hc|hc
      · exact List.all_eq_true.mp localDimensions _ hc
      exact List.all_eq_true.mp old_dimensions c (by simp at hc; rcases hc with rfl|rfl <;> simp)
    rw [correctedKernel,← nullity_eq _ _ hh.1,hh.2,← score_eq hv hl hz]
    rfl

def newKernel (c : Curve) (d : ℤ) :=
  solutions c (actualLabel d) (word d c.ps) ⊓ LinearMap.ker (unitAt c d.natAbs)

/-- Both residual equations at a single new prime follow from the
old equations, also when an old prime is three modulo four. -/
theorem newKernel_eq {c : Curve} (hc : c ∈ examples ++ [starA,starB])
    {d : ℤ} (hd : unitInput c d) :
    newKernel c d = solutions c (actualLabel d) (word d c.ps) := by
  apply inf_eq_left.mpr
  rw [← corrected_eq hc (label_mem d) (word_mem _ _)]
  intro v hv
  rw [correctedKernel,rows_zero] at hv
  apply LinearMap.mem_ker.mpr
  funext i
  apply hv (unitRow c d.natAbs i)
  apply List.mem_append.mpr
  left
  simp only [unitRow,correctedRows,symbolRows,corrected_word hd]
  split <;> simp

theorem star_new {q : ℕ} (hq : q.Prime) (hn : q ∉ oldPrimes) (b : Bool) :
    let d := signed q b
    2*countSquares shared d ≤ finrank F (newKernel starA d) ∧
    2*(3-countSquares shared d) ≤ finrank F (newKernel starB d) + 2 ∧
    2 ≤ max (finrank F (newKernel starA d)) (finrank F (newKernel starB d)) := by
  dsimp only
  rw [newKernel_eq (c := starA) (by simp) (new_star_units hq hn b (by simp)),
    newKernel_eq (c := starB) (by simp) (new_star_units hq hn b (by simp))]
  exact shared_bound _

theorem no_four_new {d : ℤ} (hd : ∀ c ∈ examples, unitInput c d) :
    ¬ ∀ c ∈ examples, finrank F (newKernel c d) ≤ 1 := by
  intro h
  apply no_common_integer d
  intro c hc
  rw [oldNullity,← newKernel_eq (List.mem_append.mpr (Or.inl hc)) (hd c hc)]
  exact h c hc

end TwistCompatibility.Elliptic.Descent

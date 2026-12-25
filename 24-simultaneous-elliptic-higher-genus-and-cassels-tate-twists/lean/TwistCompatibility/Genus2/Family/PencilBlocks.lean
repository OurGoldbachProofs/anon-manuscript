import TwistCompatibility.Genus2.Family.PencilRows
import TwistCompatibility.Genus2.Curves.LocalBasis

noncomputable section
namespace TwistCompatibility.Genus2.Curves.Pencil

local notation "𝔹" => ZMod 2

def operator (M : List ℕ) : Matrix (Fin 4) (Fin 4) 𝔹 :=
  Matrix.of fun i j => bits 4 M[j.val]! i

theorem nilpotents :
    operator CurveG.nil47 ^ 2 = 0 ∧ operator CurveF.nil7 ^ 2 = 0 ∧
      operator CurveF.nil31 ^ 2 = 0 := by
  refine ⟨?_,?_,?_⟩
  all_goals
    ext i j
    rw [sq,Matrix.mul_apply]
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    fin_cases i <;> fin_cases j <;> decide +kernel

def difference (N : List ℕ) :=
  (List.range 4).map fun i => (1 <<< i) ^^^ N[i]!

def Ends (l : List Chart) (p : ℕ) (A N : List ℕ) : Prop :=
  rowSpace 8 (graph A) = rowSpace 8 (localRows l p 0) ∧
  rowSpace 8 (graph (endpoint A N)) = rowSpace 8 (localRows l p 1) ∧
  (matrix 4 (difference N)).rank = 4 ∧ operator N ^ 2 = 0

theorem matching {u v : List ℕ} (h : matchSpace u v = true) :
    rowSpace 8 u = rowSpace 8 v := by
  simp only [matchSpace, Bool.and_eq_true,bounded_spec,beq_iff_eq] at h
  exact same_rows h.1.1.1 h.1.2 h.1.1.2 h.2

theorem checked_ends {l : List Chart} {p : ℕ} {A N : List ℕ}
    (h : endpoints l p A N = true) (hn : operator N ^ 2 = 0) :
    Ends l p A N := by
  simp only [endpoints,Bool.and_eq_true,bounded_spec,beq_iff_eq] at h
  exact ⟨matching h.1.1,matching h.1.2,(rank_eq _ _ h.2.1).symm.trans h.2.2,hn⟩

theorem actual_ends :
    Ends CurveG.charts 47 CurveG.base47 CurveG.nil47 ∧
    Ends CurveF.charts 7 CurveF.base7 CurveF.nil7 ∧
    Ends CurveF.charts 31 CurveF.base31 CurveF.nil31 :=
  ⟨checked_ends endpoints_checked.1 nilpotents.1,
    checked_ends endpoints_checked.2.1 nilpotents.2.1,
    checked_ends endpoints_checked.2.2 nilpotents.2.2⟩

end TwistCompatibility.Genus2.Curves.Pencil

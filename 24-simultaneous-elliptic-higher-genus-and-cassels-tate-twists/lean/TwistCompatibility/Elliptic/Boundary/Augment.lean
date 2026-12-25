import TwistCompatibility.Elliptic.Boundary.Witness

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary
open TwistCompatibility.Upstream
open TwistCompatibility.Upstream.Graph (Data A pair)

def shear : Pair ≃ₗ[F] Pair where
  toFun v := ![v 0,v 0+v 1]
  invFun v := ![v 0,v 0+v 1]
  map_add' v w := by ext i; fin_cases i <;> simp; abel
  map_smul' x v := by ext i; fin_cases i <;> simp [mul_add]
  left_inv v := by ext i; fin_cases i <;> simp [CharTwo.add_cancel_left]
  right_inv v := by ext i; fin_cases i <;> simp [CharTwo.add_cancel_left]

def changeBasis (d : Bool) : Pair ≃ₗ[F] Pair :=
  if d then shear else LinearEquiv.refl F Pair

theorem shear_symplectic (d : Bool) (v w : Pair) :
    pair (changeBasis d v) (changeBasis d w) = pair v w := by
  cases d <;> simp [changeBasis,shear,pair]
  grind

variable {k : ℕ} (D : Data F k) (f : Fin k → F)

def augmented (d : Bool) : Data F (k+1) where
  e := Fin.cons 0 D.e
  s := Fin.cons 0 D.s
  C := Fin.cons (changeBasis d) D.C
  line := ![1,1]
  W := Matrix.of (Fin.cons (Fin.cons 0 f) (fun i => Fin.cons (f i) (D.W i)))
  symp i := by
    cases i using Fin.cases with
    | zero => exact shear_symplectic d
    | succ j => simpa only [Fin.cons_succ] using D.symp j
  reciprocity i j := by
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [CharTwo.add_self_eq_zero,D.reciprocity]

theorem row_cons (a : F) (b : Fin k → F) (x : Pair) (v : Fin k → Pair) :
    Graph.row (Fin.cons a b) (Fin.cons x v) = a • x + Graph.row b v := by
  simp [Graph.row,Fin.sum_univ_succ]

def augmentedTest (s : Codes) (d : Bool) (z : F) : Prop :=
  ∀ x ∈ 0 :: s, (colE x = 0 ∨ colE x = ![1,1]) ∧ colH x = 0 ∧
    changeBasis d (colF x) = (A 0 0 z).mulVec (changeBasis d (colC x)) ∧
    (colE x = 0 → colF x = 0 → colC x = 0 → x = 0)

theorem avoidAugmented (T : Profile) (d : Bool) (ht : ∀ u, ∃ s ∈ T, augmentedTest s d u) :
    Witness D f T := by
  obtain ⟨z,hz⟩ := Frequency.universalBinary_closed (k+1) (augmented D f d)
  obtain ⟨s,hs,ha⟩ := ht (z 0)
  refine ⟨fun i => z i.succ,s,hs,?_⟩
  intro x hx v hE hF he
  obtain ⟨hl,hh,hc,h0⟩ := ha x hx
  have hw : Fin.cons (colC x) v = (0 : Fin (k+1) → Pair) := by
    apply hz
    · change ∃ a : F, Graph.row (Fin.cons 0 D.e) (Fin.cons (colC x) v) = a • ![1,1]
      rw [row_cons, zero_smul, zero_add, hE]
      rcases hl with h | h
      · exact ⟨0, by rw [zero_smul,h]⟩
      · exact ⟨1, by rw [one_smul,h]⟩
    intro i
    cases i using Fin.cases with
    | zero =>
      change changeBasis d (Graph.row (Fin.cons 0 f) (Fin.cons (colC x) v)) =
        (A 0 0 (z 0)).mulVec (changeBasis d (colC x))
      rw [row_cons,zero_smul,zero_add,hF,hc]
    | succ j =>
      simp only [Data.Satisfies,augmented,Fin.cons_succ]
      change D.C j (Graph.row (Fin.cons (f j) (D.W j)) (Fin.cons (colC x) v)) = _
      rw [row_cons]
      have hj := he j
      rw [hh,smul_zero,add_zero,add_comm] at hj
      exact hj
  have hv : v = 0 := by
    funext i
    simpa only [Fin.cons_succ,Pi.zero_apply] using congrFun hw i.succ
  have hv0 : colC x = 0 := by simpa only [Fin.cons_zero,Pi.zero_apply] using congrFun hw 0
  exact ⟨hv,h0 (by simp [← hE,hv,Graph.row]) (by simp [← hF,hv,Graph.row]) hv0⟩

end TwistCompatibility.Elliptic.Boundary

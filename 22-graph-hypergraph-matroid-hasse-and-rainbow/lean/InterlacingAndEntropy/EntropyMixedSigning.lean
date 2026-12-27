module
public import InterlacingAndEntropy.EntropyMixedFinite
public import InterlacingAndEntropy.MatchingAverage

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Mixed
open Finset Matrix


open scoped ComplexOrder
variable {V : Type} (G : SimpleGraph V)

def ends (e : G.edgeSet) : V × V :=
  Classical.choose (Sym2.mk_surjective e.val)

theorem ends_eq (e : G.edgeSet) : s((ends G e).1, (ends G e).2) = e.val :=
  Classical.choose_spec (Sym2.mk_surjective e.val)

theorem ends_ne (e : G.edgeSet) : (ends G e).1 ≠ (ends G e).2 := by
  apply SimpleGraph.Adj.ne (G := G)
  rw [← SimpleGraph.mem_edgeSet, ends_eq]
  exact e.prop

variable [DecidableEq V]

def edgeVec (e : G.edgeSet) (b : Bool) (i : V) : ℂ :=
  if i = (ends G e).1 then 1 else if i = (ends G e).2 then (if b then -1 else 1) else 0

def diagonalTerm (e : G.edgeSet) : Matrix V V ℂ :=
  Matrix.diagonal fun i => if i = (ends G e).1 ∨ i = (ends G e).2 then 1 else 0

theorem diagonalTerm_psd (e : G.edgeSet) : (diagonalTerm G e).PosSemidef := by
  rw [diagonalTerm, posSemidef_diagonal_iff]
  intro i
  split
  · exact zero_le_one
  · exact le_rfl

theorem update_entry (e : G.edgeSet) (b : Bool) (i j : V) :
    vecMulVec (edgeVec G e b) (star (edgeVec G e b)) i j =
    diagonalTerm G e i j + if s(i,j) = e.val then (if b then -1 else 1) else 0 := by
  have h := ends_ne G e
  rw [← ends_eq G e, vecMulVec_apply, Pi.star_apply, diagonalTerm, diagonal_apply]
  simp only [edgeVec, Sym2.eq_iff]
  split_ifs <;> simp <;> grind

variable [Fintype V] [DecidableRel G.Adj]

theorem sign_decomposition (s : G.edgeSet → Bool) :
    (∑ e, vecMulVec (edgeVec G e (s e)) (star (edgeVec G e (s e)))) =
      (∑ e, diagonalTerm G e) + Matching.signed (R := ℂ) G s := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.add_apply, update_entry, sum_add_distrib]
  congr 1
  by_cases h : G.Adj i j
  · let a : G.edgeSet := ⟨s(i,j), (SimpleGraph.mem_edgeSet G).mpr h⟩
    rw [Matching.signed_edge G s h, sum_eq_single a]
    · simp [a]
    · intro e _ he
      exact ite_eq_right (fun h' => he (Subtype.ext h'.symm))
    · simp
  · have hn (e : G.edgeSet) : s(i,j) ≠ e.val := by
      intro he
      apply h
      rw [← SimpleGraph.mem_edgeSet, he]
      exact e.prop
    simp [hn, Matching.signed, h]

theorem signing_ne (w : G.edgeSet → Bool → ℝ) (hp : ∀ e b, 0 ≤ w e b)
    (hw : ∀ e, w e false + w e true = 1) (z : ℂ) (hz : 0 < z.im) :
    (∑ s : G.edgeSet → Bool, (∏ e, (w e (s e) : ℂ)) *
      (Matching.signed (R := ℂ) G s).charpoly.eval z) ≠ 0 := by
  have hd := posSemidef_sum univ (fun e _ => diagonalTerm_psd G e)
  have hm := shift (above_scalar (V := V) z hz) hd (t := 1) (by simp)
  rw [one_smul] at hm
  have h := expectation_ne w (edgeVec G) hp
    (fun e => by rw [Fintype.sum_bool, add_comm, hw]) hm
  simp only [sign_decomposition, ← sub_sub, add_sub_cancel_right] at h
  simpa only [Matrix.eval_charpoly, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal] using h

end InterlacingAndEntropy.Mixed

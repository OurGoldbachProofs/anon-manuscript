import GracefulTreeLabelingAndDecompositions.GtlForkSum
import GracefulTreeLabelingAndDecompositions.GtlForkRanks
import GracefulTreeLabelingAndDecompositions.GtlComplement

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

theorem fork_low_impossible {k : ℕ} {f : Fin 7 → ℕ} (h : IsAlpha fork 6 k f)
    (p : f 0 ≤ k) : False := by
  have s0 := h.cross (show fork.Adj 0 1 by unfold fork; decide)
  have s1 := h.cross (show fork.Adj 1 2 by unfold fork; decide)
  have s2 := h.cross (show fork.Adj 0 3 by unfold fork; decide)
  have s3 := h.cross (show fork.Adj 3 4 by unfold fork; decide)
  have s4 := h.cross (show fork.Adj 0 5 by unfold fork; decide)
  have s5 := h.cross (show fork.Adj 5 6 by unfold fork; decide)
  have a : k < f 1 := by omega
  have b : k < f 3 := by omega
  have c : k < f 5 := by omega
  have d : f 2 ≤ k := by omega
  have e : f 4 ≤ k := by omega
  have g : f 6 ≤ k := by omega
  clear s0 s1 s2 s3 s4 s5
  have l := low_four (b := f 2) (c := f 4) (d := f 6) p (by omega) (by omega) (by omega)
    (h.inj.ne (by decide : (0 : Fin 7) ≠ 2))
    (h.inj.ne (by decide : (0 : Fin 7) ≠ 4))
    (h.inj.ne (by decide : (0 : Fin 7) ≠ 6))
    (h.inj.ne (by decide : (2 : Fin 7) ≠ 4))
    (h.inj.ne (by decide : (2 : Fin 7) ≠ 6))
    (h.inj.ne (by decide : (4 : Fin 7) ≠ 6))
  have u := high_three (k := k) (by omega) (by omega) (by omega) (h.bound 1) (h.bound 3)
    (h.bound 5) (h.inj.ne (by decide)) (h.inj.ne (by decide)) (h.inj.ne (by decide))
  have t : k = 3 := by omega
  have := l.2 t
  have := u.2 t
  clear l u
  have s := fork_sum h.toIsGraceful
  rw [gap_of_le (by omega),gap_comm (f 1) (f 2),gap_of_le (by omega),
    gap_of_le (by omega),gap_comm (f 3) (f 4),gap_of_le (by omega),
    gap_of_le (by omega),gap_comm (f 5) (f 6),gap_of_le (by omega)] at s
  omega

theorem fork_not_alpha : ¬ Alpha fork 6 := by
  rintro ⟨k,f,h⟩
  by_cases p : f 0 ≤ k
  · exact fork_low_impossible h p
  · exact fork_low_impossible h.complemented (by unfold complement; omega)

theorem strict_separation :
    ∃ G : SimpleGraph (Fin 7), G.IsTree ∧ Graceful G 6 ∧ ¬Alpha G 6 :=
  ⟨fork,fork_tree,⟨_,fork_graceful⟩,fork_not_alpha⟩

end GracefulTreeLabelingAndDecompositions

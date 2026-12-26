import TwistCompatibility.Elliptic.Dyadic.Comparison
import TwistCompatibility.Elliptic.Dyadic.Table

noncomputable section
namespace TwistCompatibility.Elliptic.Dyadic
open Boundary (offset decode_mem)

/-- One hexadecimal digit in the pair table. The two orders range over
(1,1), (1,3), (3,1), (3,3) and t is the relative label shift. -/
def cell (i j : Fin 56) (o p : Fin 2) (t : Label) : Nat :=
  pattern (shifted (row (orderedIndex (i,o)).val) 0)
    (shifted (row (orderedIndex (j,p)).val) t.val)

theorem cell_bit (i j : Fin 56) (o p : Fin 2) (t : Label) (r s : Fin 2) :
    (cell i j o p t).testBit (2*r.val+s.val) = true ↔
      ∃ l : Label, virtualRank (orderedIndex (i,o)) 0 l = r.val ∧
        virtualRank (orderedIndex (j,p)) t l = s.val := by
  have hb : entry (shifted (row (orderedIndex (j,p)).val) t.val) s < 2^8 := by
    rw [shifted,entry_encode]
    exact pack_bound _
  rw [cell,pattern_bit,common_bit _ _ hb]
  exact exists_congr fun l => and_congr (shifted_bit _ 0 l r) (shifted_bit _ t l s)

theorem all_shifts (i j : Fin 112) (t u : Label) :
    joint (shifted (row i.val) t.val) (shifted (row j.val) u.val) = true := by
  obtain ⟨l,hl⟩ := Finset.card_pos.mp ((by decide : 0 < 2).trans_le (common_labels i j t u))
  rw [Finset.mem_inter,support,support,decode_mem,decode_mem] at hl
  rw [joint,bne_iff_ne]
  intro h
  have he := congrArg (fun n : Nat => n.testBit l.val) h
  simp only [Nat.testBit_and,hl.1,hl.2,Nat.zero_testBit] at he
  contradiction

/-- Retain the normalized curve's actual index and shift, replacing only
its odd conditions by the unit planes. -/
def baselineScore (E : Normalized.Curve) (l : Label) :=
  Restoration.score E.core E.f (unitPlanes E.core) (E.model.L (offset E.shift l))

theorem baselineScore_eq (E : Normalized.Curve) (l : Label) :
    baselineScore E l = virtualRank E.profile E.shift l := by
  rw [baselineScore,unit_score]
  simp only [virtualRank,virtual,Boundary.Response.score,zero_add]
  rfl

open scoped Classical in
theorem two_models (E G : Normalized.Curve) :
    2 ≤ (Finset.univ.filter (fun l => baselineScore E l ≤ 1 ∧ baselineScore G l ≤ 1)).card := by
  have h : (Finset.univ.filter (fun l => baselineScore E l ≤ 1 ∧ baselineScore G l ≤ 1)) =
      support E.profile E.shift ∩ support G.profile G.shift := by
    ext
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_inter,support_mem,
      baselineScore_eq]
  rw [h]
  exact common_labels _ _ _ _

end TwistCompatibility.Elliptic.Dyadic

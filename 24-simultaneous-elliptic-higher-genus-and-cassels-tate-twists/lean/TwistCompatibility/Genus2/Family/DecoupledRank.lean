import TwistCompatibility.Genus2.Family.DecoupledData
import TwistCompatibility.Genus2.Family.Equation
import Mathlib.Tactic.FinCases

noncomputable section
namespace TwistCompatibility.Genus2.Curves.CurveF.Decoupled

/-- Low pivots never change a row supported on the new columns. -/
theorem independent {n : ℕ} {u v : List ℕ} (hu : ∀ x ∈ u, x < 2^n)
    (hv : ∀ y ∈ v, ∀ i : Fin n, y.testBit i.val = false) :
    rank (u ++ v) = rank u + rank v := by
  unfold rank
  rw [List.length_append]
  generalize he : u.length = k
  induction k generalizing u with
  | zero =>
    have h := List.eq_nil_of_length_eq_zero he
    simp [h,eliminate]
  | succ k ih =>
    cases u with
    | nil => simp at he
    | cons x u =>
      simp only [List.length_cons,Nat.succ.injEq] at he
      rw [Nat.succ_add,List.cons_append,eliminate,eliminate]
      by_cases hx : x = 0
      · rw [ite_eq_left (by simpa using hx),ite_eq_left (by simpa using hx)]
        exact ih (fun y hy => hu y (List.mem_cons_of_mem _ hy)) he
      have hb := hu x List.mem_cons_self
      have hv' : v.map (clearPivot x) = v := by
        refine Eq.trans (b := v.map id) ?_ (by simp)
        apply List.map_congr_left
        intro y hy
        have hz := hv y hy ⟨x.log2,(Nat.log2_lt hx).mpr hb⟩
        change y.testBit x.log2 = false at hz
        simp [clearPivot,hz]
      rw [ite_eq_right (by simpa using hx),ite_eq_right (by simpa using hx),
        List.map_append,hv',Nat.add_assoc]
      congr 1
      apply ih
      · intro y hy
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hy
        have hr' := hu r (List.mem_cons_of_mem _ hr)
        unfold clearPivot
        split
        · exact Nat.xor_lt_two_pow hr' hb
        · exact hr'
      · simpa

def position (z : Fin 64) (i : Fin 2) := z.val + 64*i.val

theorem key_parts (z : Fin 64) (i : Fin 2) :
    (∀ p ∈ Pullback.places model.active,
      Pullback.binaryKey extended.active (position z i) p = Pullback.binaryKey model.active z.val p) ∧
    Pullback.binaryKey extended.active (position z i) 193 = i.val := by
  revert z i
  decide +kernel

theorem decoupled (z : Fin 64) (i : Fin 2) :
    binaryRows extended table (position z i) = binaryRows model charts z.val ++ lastRows i := by
  let f := fun p => (localRows table p (Pullback.binaryKey extended.active (position z i) p)).map
    (project extended.active p)
  let g := fun p => (localRows charts p (Pullback.binaryKey model.active z.val p)).map
    (project model.active p)
  change (Pullback.places model.active ++ [193]).flatMap f =
    (Pullback.places model.active).flatMap g ++ lastRows i
  rw [List.flatMap_append]
  congr 1
  · rw [List.flatMap_def,List.flatMap_def]
    congr 1
    apply List.map_congr_left
    intro p hp
    dsimp only [f,g]
    rw [(key_parts z i).1 p hp]
    have hold := old_equations
    simp only [List.all_eq_true,List.mem_range,beq_iff_eq] at hold
    exact hold p hp _ (Pullback.key_bound _ _ _)
  · simp [f,(key_parts z i).2,lastRows]

theorem new_block (i : Fin 2) :
    (∀ y ∈ lastRows i, ∀ j : Fin 20, y.testBit j.val = false) ∧
    (∀ y ∈ lastRows i, y < 2^24) ∧
    rank (lastRows i) = 4*i.val := by
  fin_cases i
  · change (∀ y ∈ lastRows 0, _) ∧ (∀ y ∈ lastRows 0, _) ∧ rank (lastRows 0) = _
    rw [projected.1]
    decide +kernel
  · change (∀ y ∈ lastRows 1, _) ∧ (∀ y ∈ lastRows 1, _) ∧ rank (lastRows 1) = _
    rw [projected.2]
    decide +kernel

def updated (z : Fin 64) (i : Fin 2) :=
  nullity 24 (binaryRows extended table (position z i))

theorem exact_shift (z : Fin 64) (i : Fin 2) :
    updated z i = reduced model charts z.val + (4 - 4*i.val) := by
  have ho := verified
  simp only [validated, Bool.and_eq_true,List.all_eq_true,List.mem_range] at ho
  have hu := bounded_spec.mp (ho.1.2 z.val z.isLt).2
  obtain ⟨hv,hb,hr⟩ := new_block i
  have hs : ∀ y ∈ binaryRows model charts z.val ++ lastRows i, y < 2^24 := by
    intro y hy
    rcases List.mem_append.mp hy with h|h
    · exact (hu y h).trans (by decide)
    · exact hb y h
  have hk : rank (binaryRows model charts z.val) ≤ 20 := by
    rw [rank_eq _ _ hu]
    simpa using Matrix.rank_le_card_width (matrix 20 (binaryRows model charts z.val))
  unfold updated reduced nullity
  rw [decoupled,←nullity_eq _ _ hs,←nullity_eq _ _ hu,independent hu hv,hr]
  omega

end TwistCompatibility.Genus2.Curves.CurveF.Decoupled

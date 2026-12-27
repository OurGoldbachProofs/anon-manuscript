import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdCone

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

def topTerm (i : IndexP) := atom i - basisP (tip i) ∈ belowP (level i)

theorem topLift {p : Lattice} {w : Level} {next : IndexP → IndexP} (e : slide p w next)
    (hw : 0 < w) {i : IndexP} (h : topTerm i) : topTerm (next i) := by
  have lt : level i < w+level i := lt_add_of_pos_left _ hw
  have sm := belowMono lt.le h
  have sm' := (belowP _).add_mem sm (tipBelow lt)
  rw [sub_add_cancel] at sm'
  have j := belowShift e h
  unfold topTerm
  rw [(e i).1,(e i).2.1,(e i).2.2,sub_mul,one_mul,sub_right_comm,← mul_sub]
  exact (belowP _).sub_mem j sm'

theorem topBase (s : Sheet) : topTerm (0,0,0,s) := by
  have H (s : Sheet) {v : Level} (h : edgeWt s < v) :
      basisP (repP s) ∈ belowP v := by
    have e : tip (0,0,0,s) = repP s := by rw [tipCoords]; simp [repP]
    rw [← e]
    exact tipBelow (by rw [levelBase]; exact h)
  unfold topTerm
  rw [levelBase, atomBase, tipCoords]
  simp only [Nat.cast_zero, sub_zero, add_zero, neg_zero]
  cases s with
  | e =>
    change (1:BinaryRing)-1 ∈ belowP 0
    rw [sub_self]; exact (belowP _).zero_mem
  | a =>
    change basisP pa - 1 - basisP pa ∈ belowP wa
    rw [sub_right_comm,sub_self,zero_sub]
    exact (belowP wa).neg_mem (H .e (by decide))
  | b =>
    change basisP pb - 1 - basisP pb ∈ belowP wb
    rw [sub_right_comm,sub_self,zero_sub]
    exact (belowP wb).neg_mem (H .e (by decide))
  | c =>
    change ua*vb - basisP pc ∈ belowP (wa+wb)
    rw [ua, vb, sub_mul, mul_sub, basisProduct, mul_one, one_mul,
      show pa*pb = pc from rfl, sub_right_comm, sub_right_comm (basisP pc),
      sub_self, zero_sub]
    exact (belowP _).sub_mem ((belowP _).neg_mem (H .a (by decide)))
      ((belowP _).sub_mem (H .b (by decide)) (H .e (by decide)))

theorem triangular (i : IndexP) : topTerm i := by
  induction i using atomCases with
  | base => exact topBase _
  | u i j k s h => exact topLift (i := (i,j,k,s)) slideX (by decide) h
  | v i j k s h => exact topLift (i := (i,j,k,s)) slideY (by decide) h
  | w i j k s h => exact topLift (i := (i,j,k,s)) slideD (by decide) h

end KaplanskyCharZeroAndTorsionFreeGroupRings

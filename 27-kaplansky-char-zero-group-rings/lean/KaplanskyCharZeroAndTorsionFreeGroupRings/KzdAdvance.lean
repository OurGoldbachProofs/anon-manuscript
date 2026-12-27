import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdPerturb

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

variable {u v w : Level} {x : BinaryRing}

theorem plainGroup (g : P) (hw : 0 ≤ w) (h : x ∈ band v)
    (ha : initial (w+v) ((basisP g-1)*x)) : basisP g*x ∈ band v := by
  have he := bandMono (le_add_of_nonneg_left hw) (initMem ha)
  rw [sub_mul, one_mul] at he
  simpa only [sub_add_cancel] using (band _).add_mem he h

theorem advanceScalar (g : P) (p : Lattice) (hw : 0 ≤ w) (hu : epsP+(w+u) ≤ floorP+floorP)
    (hs : actsP u (sh p-1)) (h : x ∈ band v) (ha : initial (w+v) ((basisP g-1)*x)) :
    initial (w+(u+v)) ((basisP g-1)*((sh p-1)*x)) := by
  have hi := hs.2 ha
  rw [add_left_comm u w] at hi
  apply approx hi
  have hc := bandMono (add_le_add_left hu v) (commutatorError g p (plainGroup g hw h ha))
  rw [add_assoc epsP, add_assoc w, add_comm epsP] at hc
  rw [← mul_assoc, ← mul_assoc (sh p - 1), ← sub_mul]
  rw [show (basisP g-1)*(sh p-1)-(sh p-1)*(basisP g-1) =
    (basisP g-1)*sh p-sh p*(basisP g-1) by noncomm_ring]
  exact hc

theorem levelBase (s : Sheet) : level (0,0,0,s) = edgeWt s := by simp [level]

theorem advanceAll (g : P) (hw : 0 ≤ w) (bt : w ≤ wa)
    (h : ∀ s, initial (w+edgeWt s) ((basisP g-1)*tailP s)) :
    actsP w (basisP g-1) := by
  have hi : ∀ i, initial (w+level i) ((basisP g-1)*atom i) := by
    intro i
    induction i using atomCases with
    | base s => rw [atomBase, levelBase]; exact h s
    | u i j k s ih =>
      rw [levelX, atomX]
      exact advanceScalar g _ hw ((add_le_add_right (add_le_add_left bt wx) epsP).trans
        (by decide)) actionX (bandAtom _) ih
    | v i j k s ih =>
      rw [levelY, atomY]
      exact advanceScalar g _ hw ((add_le_add_right (add_le_add_left bt wy) epsP).trans
        (by decide)) actionY (bandAtom _) ih
    | w i j k s ih =>
      rw [levelD, atomD]
      exact advanceScalar g _ hw ((add_le_add_right (add_le_add_left bt wd) epsP).trans
        (by decide)) actionD (bandAtom _) ih
  apply actionTest _ hi
  apply raisesTest
  intro p i
  have hc := commutatorError g p (plainGroup g hw (bandAtom i) (hi i))
  have hb := bandMono (add_le_add_left (bt.trans (by decide : wa ≤ floorP+floorP)) _) hc
  rw [sub_mul, mul_assoc, mul_assoc] at hb
  simpa only [sub_add_cancel] using
    (band _).add_mem hb (shStable p (initMem (hi i)))

end KaplanskyCharZeroAndTorsionFreeGroupRings

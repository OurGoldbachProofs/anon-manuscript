import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdBranches

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

theorem startsV : initial wb vb := tailStarts .b

theorem startsYY : initial (wb+wb) (vb*vb) := by
  rw [vSquare]
  change initial wy yb
  simpa only [edgeWt,tailP,add_zero,mul_one] using actionY.2 (tailStarts .e)

theorem stablePc (w : Level) (x : BinaryRing) (h : x ∈ band w)
    (hs : initial (wb+w) (vb*x)) : basisP pc*x ∈ band w := by
  rw [pc, ← basisProduct, mul_assoc]
  have b := plainGroup pb (by decide : 0 ≤ wb) h hs
  have k := bandMono (le_add_of_nonneg_left (by decide : 0 ≤ wa)) (actionA.1 b)
  unfold ua at k
  rw [sub_mul, one_mul] at k
  simpa only [sub_add_cancel] using (band _).add_mem k b

theorem actionB : actsP wb vb := by
  apply advanceAll pb (by decide) (by decide)
  intro s
  change initial _ (vb * tailP s)
  cases s
  · rw [tailP, edgeWt, add_zero, mul_one]
    exact startsV
  · change initial (wb+wa) (vb*ua)
    rw [swapError, add_comm wb wa]
    apply perturb (actionA.2 startsV)
    have h := stablePc 0 1 (initMem (tailStarts .e)) (by rw [add_zero,mul_one]; exact startsV)
    rw [mul_one] at h
    exact bandMono (by decide : epsP+(wa+wb) ≤ wd+0) (actionD.1 h)
  · exact startsYY
  · change initial (wb+(wa+wb)) (vb*(ua*vb))
    rw [← mul_assoc, swapError, add_mul, mul_assoc, mul_assoc, add_left_comm]
    apply perturb (actionA.2 startsYY)
    exact bandMono (by decide : epsP+(wa+(wb+wb)) ≤ wd+wb)
      (actionD.1 (stablePc wb vb (initMem startsV) startsYY))

theorem actionTail (s : Sheet) : actsP (edgeWt s) (tailP s) := by
  cases s
  · rw [edgeWt, tailP]
    exact ⟨fun {_ _} h => by rwa [one_mul,zero_add],
      fun {_ _} h => by rwa [one_mul,zero_add]⟩
  · exact actionA
  · exact actionB
  · exact actionMul actionA actionB

theorem actionAtom (i : IndexP) : actsP (level i) (atom i) := by
  induction i using atomCases with
  | base s => rw [atomBase, levelBase]; exact actionTail s
  | u i j k s ih => rw [atomX, levelX]; exact actionMul actionX ih
  | v i j k s ih => rw [atomY, levelY]; exact actionMul actionY ih
  | w i j k s ih => rw [atomD, levelD]; exact actionMul actionD ih

theorem bandProduct {x y : BinaryRing} {u v : Level} (h : x ∈ band u) (k : y ∈ band v) :
    x*y ∈ band (u+v) := by
  induction h using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨t,i,hi,rfl⟩ := hf
    rw [mul_assoc]
    exact shStable t (bandMono (add_le_add_left hi v) ((actionAtom i).1 k))
  | zero => rw [zero_mul]; exact (band _).zero_mem
  | add a b _ _ ih jh => rw [add_mul]; exact (band _).add_mem ih jh
  | neg a _ ih => rw [neg_mul]; exact (band _).neg_mem ih

theorem initialProduct {x y : BinaryRing} {u v : Level} (h : initial u x) (k : initial v y) :
    initial (u+v) (x*y) := by
  obtain ⟨i,rfl,hi⟩ := h
  apply approx ((actionAtom i).2 k)
  rw [← sub_mul, add_right_comm]
  exact bandProduct hi (initMem k)

end KaplanskyCharZeroAndTorsionFreeGroupRings

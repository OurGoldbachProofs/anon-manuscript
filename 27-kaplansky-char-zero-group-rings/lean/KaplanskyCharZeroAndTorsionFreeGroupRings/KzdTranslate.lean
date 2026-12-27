import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdPolynomial

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

theorem positiveStep {p : Lattice} {w v : Level} {next : IndexP → IndexP}
    (e : slide p w next) (hw : 0 < w) {x : BinaryRing} (h : x ∈ polyBand v) :
    sh p * x - x ∈ polyBand (v+epsP) := by
  induction h using AddSubgroup.closure_induction with
  | mem a ha =>
    obtain ⟨i,hi,rfl⟩ := ha
    rw [← sub_one_mul, ← (e i).2.1]
    exact polyMem (by rw [(e i).1]; exact epsLe (hi.trans_lt (lt_add_of_pos_left _ hw)))
  | zero => simp
  | add a b _ _ ih jh =>
    rw [mul_add, add_sub_add_comm]
    exact (polyBand _).add_mem ih jh
  | neg a _ ih =>
    rw [mul_neg, ← neg_sub_neg, neg_neg, neg_neg]
    simpa only [neg_sub] using (polyBand _).neg_mem ih

def shiftUp (p : Lattice) : Prop :=
  ∀ ⦃x w⦄, x ∈ polyBand w → sh p*x-x ∈ polyBand (w+epsP)

theorem positiveKeep {p : Lattice} (h : shiftUp p) {x w} (hx : x ∈ polyBand w) :
    sh p*x ∈ polyBand w := by
  have e := polyMono (le_add_of_nonneg_right epsPos.le) (h hx)
  simpa only [sub_add_cancel] using (polyBand _).add_mem e hx

theorem shiftPlus {p q : Lattice} (h : shiftUp p) (k : shiftUp q) : shiftUp (p+q) := by
  intro x v hx
  rw [shAdd, mul_assoc]
  simpa only [sub_add_sub_cancel] using (polyBand _).add_mem (h (positiveKeep k hx)) (k hx)

theorem shiftNat {p : Lattice} (h : shiftUp p) (n : ℕ) : shiftUp (n • p) := by
  induction n with
  | zero => intro x w _; rw [zero_smul,shZero,one_mul,sub_self]; exact (polyBand _).zero_mem
  | succ n ih => rw [succ_nsmul]; exact shiftPlus ih h

theorem positiveTranslate {p : Lattice} (h : 0 ≤ p) : shiftUp p := by
  rcases p with ⟨i,j,k⟩
  obtain ⟨hi,hj,hk⟩ := (show 0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k from h)
  have e : ((i,j,k) : Lattice) = i.toNat • ((1,0,0) : Lattice) +
      j.toNat • ((0,1,0) : Lattice) + k.toNat • ((0,0,1) : Lattice) := by
    simp [Prod.smul_mk,hi,hj,hk]
  rw [e]
  exact shiftPlus (shiftPlus (shiftNat (fun {_ _} => positiveStep slideX (by decide)) i.toNat)
    (shiftNat (fun {_ _} => positiveStep slideY (by decide)) j.toNat)) (shiftNat (fun {_ _} => positiveStep slideD (by decide)) k.toNat)

end KaplanskyCharZeroAndTorsionFreeGroupRings

import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdGenerators
import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdBranchesB

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

def coordP (i : IndexP) : Lattice := (i.1,i.2.1,i.2.2.1)

def tip (i : IndexP) := vectorP (coordP i) * repP i.2.2.2

theorem tipCoords (i j k : ℕ) (s : Sheet) :
    tip (i,j,k,s) = ⟨(i-k,j+k,-(k:ℤ)),s⟩ := by
  unfold tip
  change times _ _ = _
  simp [coordP, vectorP, transP, repP, times, turn, compose, twistLeft]

theorem tipInj : Function.Injective tip := by
  rintro ⟨i,j,k,s⟩ ⟨a,b,c,t⟩ h
  rw [tipCoords, tipCoords] at h
  obtain ⟨e,rfl⟩ := P.mk.inj h
  simp at e
  simp only [Prod.mk.injEq, and_true]
  omega

theorem tipBasis (i : IndexP) :
    basisP (tip i) = sh (coordP i) * basisP (repP i.2.2.2) := by
  rw [sh, basisProduct, tip]

def nextX (i : IndexP) : IndexP := (i.1+1,i.2)
def nextY (i : IndexP) : IndexP := (i.1,i.2.1+1,i.2.2)
def nextD (i : IndexP) : IndexP := (i.1,i.2.1,i.2.2.1+1,i.2.2.2)

def slide (p : Lattice) (w : Level) (next : IndexP → IndexP) : Prop :=
  ∀ i, level (next i) = w + level i ∧
    atom (next i) = (sh p-1) * atom i ∧
    basisP (tip (next i)) = sh p * basisP (tip i)

theorem slideX : slide (1,0,0) wx nextX := by
  rintro ⟨i,j,k,s⟩
  refine ⟨levelX i j k s,atomX i j k s,?_⟩
  rw [tipBasis,tipBasis,← mul_assoc,← shAdd]
  simp [nextX, coordP, add_comm]

theorem slideY : slide (0,1,0) wy nextY := by
  rintro ⟨i,j,k,s⟩
  refine ⟨levelY i j k s,atomY i j k s,?_⟩
  rw [tipBasis,tipBasis,← mul_assoc,← shAdd]
  simp [nextY, coordP, add_comm]

theorem slideD : slide (0,0,1) wd nextD := by
  rintro ⟨i,j,k,s⟩
  refine ⟨levelD i j k s,atomD i j k s,?_⟩
  rw [tipBasis,tipBasis,← mul_assoc,← shAdd]
  simp [nextD, coordP, add_comm]

noncomputable def belowP (w : Level) := AddSubgroup.closure
  {x : BinaryRing | ∃ i, level i < w ∧ x = basisP (tip i)}

theorem belowMono {u v : Level} (h : u ≤ v) : belowP u ≤ belowP v := by
  apply AddSubgroup.closure_mono
  rintro x ⟨i,hi,rfl⟩
  exact ⟨i,hi.trans_le h,rfl⟩

theorem tipBelow {i : IndexP} {v : Level} (h : level i < v) :
    basisP (tip i) ∈ belowP v := AddSubgroup.subset_closure ⟨i,h,rfl⟩

theorem belowShift {p : Lattice} {w v : Level} {next : IndexP → IndexP}
    (e : slide p w next) {x : BinaryRing} (h : x ∈ belowP v) :
    sh p * x ∈ belowP (w+v) := by
  induction h using AddSubgroup.closure_induction with
  | mem a ha =>
    obtain ⟨i,hi,rfl⟩ := ha
    rw [← (e i).2.2]
    exact tipBelow (by rw [(e i).1]; exact add_lt_add_right hi w)
  | zero => rw [mul_zero]; exact (belowP _).zero_mem
  | add a b _ _ ih jh => rw [mul_add]; exact (belowP _).add_mem ih jh
  | neg a _ ih => rw [mul_neg]; exact (belowP _).neg_mem ih

end KaplanskyCharZeroAndTorsionFreeGroupRings

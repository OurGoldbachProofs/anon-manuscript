import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdWeights

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

def vectorP (v : Lattice) : P := transP (v.1-v.2.2) (v.2.1+v.2.2) (-v.2.2)

noncomputable def sh (v : Lattice) := basisP (vectorP v)

theorem binTwo (x : BinaryRing) : x+x=0 := by
  ext g
  change x.coeff g + x.coeff g = 0
  exact (by decide : ∀ t : ZMod 2, t+t=0) _

theorem binNeg (x : BinaryRing) : -x=x := neg_eq_of_add_eq_zero_left (binTwo x)

theorem shAdd (v w : Lattice) : sh (v+w)=sh v * sh w := by
  rw [sh, sh, sh, basisProduct, vectorP, vectorP, vectorP, translateMul]
  apply congrArg basisP; simp [transP] ; omega

theorem shZero : sh 0 = 1 := by
  change basisP (1 : P) = 1
  rfl

theorem shComm (v w : Lattice) : Commute (sh v) (sh w) := by
  unfold Commute SemiconjBy
  rw [← shAdd, add_comm, shAdd]

noncomputable def xa := sh (1,0,0) - 1
noncomputable def yb := sh (0,1,0) - 1
noncomputable def dz := sh (0,0,1) - 1
noncomputable def ua := basisP pa - 1
noncomputable def vb := basisP pb - 1

noncomputable def tailP : Sheet → BinaryRing
  | .e => 1
  | .a => ua
  | .b => vb
  | .c => ua*vb

noncomputable def atom (i : IndexP) :=
  xa ^ i.1 * (yb ^ i.2.1 * (dz ^ i.2.2.1 * tailP i.2.2.2))

theorem atomBase (s : Sheet) : atom (0,0,0,s) = tailP s := by simp [atom]

theorem atomX (i j k : ℕ) (s : Sheet) : atom (i+1,j,k,s) = xa * atom (i,j,k,s) := by
  simp only [atom, pow_succ', mul_assoc]

theorem atomY (i j k : ℕ) (s : Sheet) : atom (i,j+1,k,s) = yb * atom (i,j,k,s) := by
  have hc : Commute yb xa :=
    ((shComm _ _).sub_left (Commute.one_left _)).sub_right (Commute.one_right _)
  simp only [atom, pow_succ', mul_assoc, (hc.pow_right i).left_comm]

theorem atomD (i j k : ℕ) (s : Sheet) : atom (i,j,k+1,s) = dz * atom (i,j,k,s) := by
  have hc : Commute dz xa :=
    ((shComm _ _).sub_left (Commute.one_left _)).sub_right (Commute.one_right _)
  have hd : Commute dz yb :=
    ((shComm _ _).sub_left (Commute.one_left _)).sub_right (Commute.one_right _)
  simp only [atom, pow_succ', mul_assoc, (hc.pow_right i).left_comm, (hd.pow_right j).left_comm]

theorem atomCases {q : IndexP → Prop} (base : ∀ s, q (0,0,0,s))
    (u : ∀ i j k s, q (i,j,k,s) → q (i+1,j,k,s))
    (v : ∀ i j k s, q (i,j,k,s) → q (i,j+1,k,s))
    (w : ∀ i j k s, q (i,j,k,s) → q (i,j,k+1,s)) (t : IndexP) : q t := by
  rcases t with ⟨i,j,k,s⟩
  induction i with
  | succ i ih => exact u _ _ _ _ ih
  | zero =>
    induction j with
    | succ j ih => exact v _ _ _ _ ih
    | zero =>
      induction k with
      | succ k ih => exact w _ _ _ _ ih
      | zero => exact base _

end KaplanskyCharZeroAndTorsionFreeGroupRings

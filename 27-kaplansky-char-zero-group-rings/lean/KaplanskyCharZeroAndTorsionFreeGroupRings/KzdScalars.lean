import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdBand

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

theorem scalarAction (p : Lattice) (w : Level)
    (h : ∀ i, ∃ j, level j = w+level i ∧ atom j = (sh p-1)*atom i) :
    actsP w (sh p-1) := by
  have aux (i : IndexP) : initial (w+level i) ((sh p-1)*atom i) := by
    obtain ⟨j,e,f⟩ := h i
    rw [← e, ← f]
    exact starts _
  apply actionTest _ aux
  apply raisesTest
  intro t i
  rw [((shComm p t).sub_left (Commute.one_left _)).left_comm]
  exact shStable t (initMem (aux i))

theorem actionX : actsP wx xa :=
  scalarAction (1,0,0) wx fun ⟨i,j,k,s⟩ => ⟨_,levelX i j k s,atomX i j k s⟩

theorem actionY : actsP wy yb :=
  scalarAction (0,1,0) wy fun ⟨i,j,k,s⟩ => ⟨_,levelY i j k s,atomY i j k s⟩

theorem actionD : actsP wd dz :=
  scalarAction (0,0,1) wd fun ⟨i,j,k,s⟩ => ⟨_,levelD i j k s,atomD i j k s⟩

def floorP : Level := toLex (4,toLex (0,0))

theorem weakRaise {u w : Level} {a : BinaryRing} (h : u ≤ w) (ha : raises w a) :
    raises u a := fun {_ _} hx => bandMono (add_le_add_left h _) (ha hx)

theorem diffShift (t : Lattice) : raises floorP (sh t - 1) := by
  have plus {p q : Lattice} (hp : raises floorP (sh p-1)) (hq : raises floorP (sh q-1)) :
      raises floorP (sh (p+q)-1) := by
    intro v x hx
    rw [shAdd, show sh p*sh q-1 = sh p*(sh q-1)+(sh p-1) by
      rw [mul_sub,mul_one]; abel, add_mul, mul_assoc]
    exact (band _).add_mem (shStable p (hq hx)) (hp hx)
  have neg {p : Lattice} (hp : raises floorP (sh p-1)) : raises floorP (sh (-p)-1) := by
    intro v x hx
    have h := (band _).neg_mem (shStable (-p) (hp hx))
    rw [← mul_assoc, mul_sub, ← shAdd, neg_add_cancel, shZero, mul_one, ← neg_mul, neg_sub] at h
    exact h
  have z {p : Lattice} (hp : raises floorP (sh p-1)) (n : ℤ) :
      raises floorP (sh (n • p)-1) := by
    induction n using Int.induction_on with
    | zero =>
      rw [zero_smul, shZero, sub_self]
      intro v x _; rw [zero_mul]; exact (band _).zero_mem
    | succ n ih => rw [add_smul,one_smul]; exact plus ih hp
    | pred n ih => rw [sub_smul,one_smul,sub_eq_add_neg (_ • p : Lattice)]; exact plus ih (neg hp)
  obtain ⟨i,j,k⟩ := t
  rw [show ((i,j,k) : Lattice) = i • ((1,0,0) : Lattice) + j • ((0,1,0) : Lattice) +
      k • ((0,0,1) : Lattice) by simp [Prod.smul_mk]]
  exact plus (plus (z (weakRaise (by decide : floorP ≤ wx) actionX.1) i)
    (z (weakRaise (by decide : floorP ≤ wy) actionY.1) j))
    (z (weakRaise (by decide : floorP ≤ wd) actionD.1) k)

end KaplanskyCharZeroAndTorsionFreeGroupRings

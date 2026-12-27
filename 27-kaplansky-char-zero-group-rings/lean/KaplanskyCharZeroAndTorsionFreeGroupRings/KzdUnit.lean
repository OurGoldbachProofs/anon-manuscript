import Mathlib.Algebra.Field.ZMod
import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdGardam
import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdUnique

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

theorem binaryAt {l : List P} (h : l.Nodup) (g : P) :
    (binarySum l).coeff g = if g ∈ l then 1 else 0 := by
  induction l with
  | nil => simp [binarySum]
  | cons a l ih =>
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp h
    change (basisP a + binarySum l).coeff g = _
    by_cases eq : a = g
    · subst g; simp [basisP, ih hl, hn]
    · simp [basisP, ih hl, Ne.symm eq]

theorem binarySupport {l : List P} (h : l.Nodup) : (binarySum l).coeff.support = l.toFinset := by
  ext g
  simp [Finsupp.mem_support_iff, binaryAt h]

theorem gardamSize : (binarySum supportG).coeff.support.card = 21 := by
  have d : supportG.Nodup := by decide +kernel
  rw [binarySupport d, List.toFinset_card_of_nodup d]
  rfl

theorem gardamUnit : IsUnit (binarySum supportG) :=
  ⟨⟨_, _, gardamForward, gardamBackward⟩, rfl⟩

theorem gardamNontrivial (g : P) (r : ZMod 2) : binarySum supportG ≠ MonoidAlgebra.single g r := by
  intro h
  have p := gardamSize
  rw [h, MonoidAlgebra.coeff_single] at p
  by_cases hr : r = 0
  · simp [hr] at p
  · simp [Finsupp.support_single g hr] at p

theorem promislowNotUP : ¬ UniqueProds P := by
  intro hu
  let := groupUPtoTUP (G := P)
  obtain ⟨g,r,_,h⟩ := unitTUP gardamForward
  exact gardamNontrivial g r h

end KaplanskyCharZeroAndTorsionFreeGroupRings

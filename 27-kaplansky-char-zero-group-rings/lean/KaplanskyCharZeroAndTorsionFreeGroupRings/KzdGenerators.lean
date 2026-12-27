import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdLattice
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Group

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

def repP (i : Sheet) : P := ⟨(0,0,0),i⟩

theorem pNormal (g : P) :
    g = (pa^2)^g.v.1 * (pb^2)^g.v.2.1 * (pc^2)^g.v.2.2 * repP g.s := by
  have aux (t : Lattice) (n : ℤ) :
      latticeMap (.ofAdd t) ^ n = latticeMap (.ofAdd (n • t)) := by
    rw [← map_zpow]
    rfl
  rw [paSq, pbSq, pcSq]
  change g = latticeMap (.ofAdd (1,0,0)) ^ g.v.1 * latticeMap (.ofAdd (0,1,0)) ^ g.v.2.1 *
    latticeMap (.ofAdd (0,0,1)) ^ g.v.2.2 * _
  rw [aux, aux, aux]
  rcases g with ⟨⟨x,y,z⟩,s⟩
  simp [show ∀ t : Lattice, latticeMap (.ofAdd t) = P.mk t .e from fun _ => rfl, repP, show ∀ g h : P, g*h = times g h from fun _ _ => rfl, times,
    turn, compose, twistLeft, Prod.smul_mk]

theorem generatedP (g : P) : g ∈ Subgroup.closure ({pa,pb} : Set P) := by
  let H := Subgroup.closure ({pa,pb} : Set P)
  have a : pa ∈ H := Subgroup.subset_closure (by simp)
  have b : pb ∈ H := Subgroup.subset_closure (by simp)
  have c : pc ∈ H := H.mul_mem a b
  have r (s : Sheet) : repP s ∈ H := by
    cases s
    exact H.one_mem
    exact a
    exact b
    exact c
  rw [pNormal g]
  exact H.mul_mem (H.mul_mem (H.mul_mem (H.zpow_mem (H.pow_mem a _) _)
    (H.zpow_mem (H.pow_mem b _) _)) (H.zpow_mem (H.pow_mem c _) _)) (r _)

theorem pExt {H : Type*} [Group H] (f g : P →* H) (a : f pa = g pa) (b : f pb = g pb) :
    f = g := by
  apply MonoidHom.ext
  intro h
  rw [pNormal h]
  have r (s : Sheet) : f (repP s) = g (repP s) := by
    cases s
    · change f 1 = g 1
      rw [map_one, map_one]
    · exact a
    · exact b
    · change f (pa*pb) = g (pa*pb)
      rw [map_mul, map_mul, a, b]
  simp only [pc, map_mul, map_zpow, map_pow, a, b, r]

end KaplanskyCharZeroAndTorsionFreeGroupRings

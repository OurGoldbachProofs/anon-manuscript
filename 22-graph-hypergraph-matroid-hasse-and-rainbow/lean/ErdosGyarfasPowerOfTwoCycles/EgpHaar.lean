import Mathlib
import ErdosGyarfasPowerOfTwoCycles.EgpSearch
import ErdosGyarfasPowerOfTwoCycles.EgpCayley

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ErdosGyarfasPowerOfTwoCycles

variable {M : Type*} [Group M] [DecidableEq M]

theorem rootExclusion {S : Set M} (D : M → List M)
    (adj : ∀ x y, (SimpleGraph.mulCayley S).Adj x y → y ∈ D x)
    {n : ℕ} (cert : exclude D 1 n 1 [1] = true) :
    ¬ HasCycle (SimpleGraph.mulCayley S) (n+1) := by
  intro hc
  obtain ⟨_,f,hi,ha⟩ := cycleCriterion.mp hc
  let g (i : Fin (n+1)) := (f 0)⁻¹ * f i
  have inj : Function.Injective g := fun _ _ e => hi (mul_left_cancel e)
  apply excludeAt D g inj
  · intro i
    exact adj _ _ (SimpleGraph.mulCayley_adj_mul_iff_right.mpr (ha i))
  · simpa [g] using cert

def mirrorSet : Finset (DihedralGroup 19) :=
  {DihedralGroup.sr 0, DihedralGroup.sr 1, DihedralGroup.sr 8}

def mirrorRows (x : DihedralGroup 19) : List (DihedralGroup 19) :=
  [x*DihedralGroup.sr 0,x*DihedralGroup.sr 1,x*DihedralGroup.sr 8]

abbrev mirrors := SimpleGraph.mulCayley (mirrorSet : Set (DihedralGroup 19))

theorem mirrorAdj (x y : DihedralGroup 19) (h : mirrors.Adj x y) : y ∈ mirrorRows x := by
  obtain ⟨_,a,ha,he⟩ := (SimpleGraph.mulCayley_adj' _ _ _).mp h
  have ai : a⁻¹ = a := by
    simp only [mirrorSet,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> rfl
  have e : y = x*a := by
    rcases he with h' | h'
    · exact h'.symm
    · rw [h']
      exact (mul_inv_cancel_right y a).symm.trans (by rw [ai])
  rw [e]
  simp only [mirrorSet,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl <;> simp [mirrorRows]

set_option maxHeartbeats 2500000 in
theorem mirrorWall :
    ¬ HasCycle mirrors 4 ∧ ¬ HasCycle mirrors 8 ∧ HasCycle mirrors 16 := by
  have a : ¬ HasCycle mirrors 4 := rootExclusion (n := 3) mirrorRows mirrorAdj (by decide +kernel)
  have b : ¬ HasCycle mirrors 8 := rootExclusion (n := 7) mirrorRows mirrorAdj (by decide +kernel)
  exact ⟨a,b,((dihedral mirrorSet (by decide +kernel) (by decide +kernel)).resolve_left a).resolve_left b⟩

end ErdosGyarfasPowerOfTwoCycles

#print axioms ErdosGyarfasPowerOfTwoCycles.rootExclusion
#print axioms ErdosGyarfasPowerOfTwoCycles.mirrorAdj
#print axioms ErdosGyarfasPowerOfTwoCycles.mirrorWall

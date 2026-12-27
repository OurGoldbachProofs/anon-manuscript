import SerreUniformitySiegelAndNonSplitCartan.SusSFour

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Symplectic
variable {K : Type*} [Field K]

def rootA : Quad K →ₗ[K] Quad K where
  toFun x := (x.1 + x.2.2.2, x.2.1, x.2.2.1, x.2.2.2)
  map_add' := by intros; ext <;> simp; ring
  map_smul' := by intros; ext <;> simp; ring

theorem rootAInside : klingen (rootA (K := K)) := by
  constructor
  · intro x y
    simp [rootA, altFour]
    ring
  · exact ⟨1, by ext <;> simp [rootA, eA]⟩

theorem rootAStep : rootA (eD (K := K)) = eD + eA := by
  ext <;> simp [rootA, eA, eD]

def rootB : Quad K →ₗ[K] Quad K where
  toFun x := (x.1, x.2.1 + x.2.2.1, x.2.2.1, x.2.2.2)
  map_add' := by intros; ext <;> simp; ring
  map_smul' := by intros; ext <;> simp; ring

theorem rootBInside : klingen (rootB (K := K)) := by
  constructor
  · intro x y
    simp [rootB, altFour]
    ring
  · exact ⟨1, by ext <;> simp [rootB, eA]⟩

theorem rootBStep : rootB (eC (K := K)) = eC + eB := by
  ext <;> simp [rootB, eB, eC]

def rootC : Quad K →ₗ[K] Quad K where
  toFun x := (x.1, x.2.1, x.2.2.1 + x.2.1, x.2.2.2)
  map_add' := by intros; ext <;> simp; ring
  map_smul' := by intros; ext <;> simp; ring

theorem rootCInside : klingen (rootC (K := K)) := by
  constructor
  · intro x y
    simp [rootC, altFour]
    ring
  · exact ⟨1, by ext <;> simp [rootC, eA]⟩

theorem rootCStep : rootC (eB (K := K)) = eB + eC := by
  ext <;> simp [rootC, eB, eC]

def rootAB : Quad K →ₗ[K] Quad K where
  toFun x := (x.1 + (x.2.2.1 + x.2.2.2), x.2.1 + (x.2.2.1 + x.2.2.2), x.2.2.1, x.2.2.2)
  map_add' := by intros; ext <;> simp <;> ring
  map_smul' := by intros; ext <;> simp <;> ring

theorem rootABInside : klingen (rootAB (K := K)) := by
  constructor
  · intro x y
    simp [rootAB, altFour]
    ring
  · exact ⟨1, by ext <;> simp [rootAB, eA]⟩

theorem rootABStep : rootAB (eD (K := K)) = eD + (eA + eB) := by
  ext <;> simp [rootAB, eA, eB, eD]

end SerreUniformitySiegelAndNonSplitCartan.Symplectic

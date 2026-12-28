import NoetherCalogeroMoserAndBrauerObstructions.NcmBNonvanishing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

/-- The six images of the polycyclic generators in the SmallGroups presentation
with identifier (64,149). Their normal form indices are 44, 2, 25, 4, 1, 8. -/
def brauerFst : Brauer64 := ⟨1,0,6,0⟩
def brauerThird : Brauer64 := ⟨0,1,4,1⟩
def brauerCentral : Brauer64 := ⟨0,0,0,1⟩

theorem brauer_pc_powers :
    brauerFst^2 = 1 ∧ brauerThird^2 = 1 ∧ brauerCentral^2 = 1 ∧ brauerC^8 = 1 :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem brauer_pc_relations :
    brauerC * brauerFst = brauerFst * brauerC * brauerC^2 ∧
    brauerThird * brauerFst = brauerFst * brauerThird * brauerCentral ∧
    brauerThird * brauerC = brauerC * brauerThird * brauerC^4 ∧
    brauerC^2 * brauerFst = brauerFst * brauerC^2 * brauerC^4 :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem brauer_pc_center (g : Brauer64) :
    brauerCentral*g = g*brauerCentral ∧ brauerC^4*g = g*brauerC^4 := by
  have h : brauerWeight 0 0 = 1 := by decide +kernel
  have j : ∀ n m, 4 * brauerWeight n m = 4 := by decide +kernel
  change brauerMul ⟨0,0,0,1⟩ g = brauerMul g ⟨0,0,0,1⟩ ∧
    brauerMul ⟨0,0,4,0⟩ g = brauerMul g ⟨0,0,4,0⟩
  simp [brauerMul,h,j,add_comm]

theorem brauerC_lifts (l : ZMod 8) : brauerC ^ l.val = ⟨0,0,l,0⟩ := by
  have all : ∀ z : ZMod 8,
      z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7 := by
    decide +kernel
  rcases all l with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem brauer_factor (g : Brauer64) :
    g = brauerA ^ g.n.val * brauerB ^ g.m.val * brauerC ^ g.l.val * brauerCentral ^ g.k.val := by
  have h : brauerWeight 0 0 = 1 := by decide +kernel
  have ha : brauerA ^ g.n.val = ⟨g.n,0,0,0⟩ := by
    generalize g.n = n
    rcases brauerBit_cases n with rfl|rfl <;> rfl
  have hb : brauerB ^ g.m.val = ⟨0,g.m,0,0⟩ := by
    generalize g.m = m
    rcases brauerBit_cases m with rfl|rfl <;> rfl
  have hk : brauerCentral ^ g.k.val = ⟨0,0,0,g.k⟩ := by
    generalize g.k = k
    rcases brauerBit_cases k with rfl|rfl <;> rfl
  rw [ha,hb,hk,brauerC_lifts]
  change g = brauerMul (brauerMul (brauerMul ⟨g.n,0,0,0⟩ ⟨0,g.m,0,0⟩) ⟨0,0,g.l,0⟩) ⟨0,0,0,g.k⟩
  simp [brauerMul,h]

theorem brauer_pc_generate :
    Subgroup.closure {brauerFst,brauerC,brauerThird} = ⊤ := by
  let H := Subgroup.closure {brauerFst,brauerC,brauerThird}
  have hf : brauerFst ∈ H := Subgroup.subset_closure (by simp)
  have hc : brauerC ∈ H := Subgroup.subset_closure (by simp)
  have ht : brauerThird ∈ H := Subgroup.subset_closure (by simp)
  have hx : brauerCentral ∈ H := by
    rw [show brauerCentral = (brauerFst * brauerThird)⁻¹ * (brauerThird * brauerFst) by rfl]
    exact H.mul_mem (H.inv_mem (H.mul_mem hf ht)) (H.mul_mem ht hf)
  have ha : brauerA ∈ H := by
    rw [show brauerA = brauerFst * brauerC^2 by rfl]
    exact H.mul_mem hf (H.pow_mem hc _)
  have hb : brauerB ∈ H := by
    rw [show brauerB = brauerThird * brauerC^4 * brauerCentral by rfl]
    exact H.mul_mem (H.mul_mem ht (H.pow_mem hc _)) hx
  apply top_unique
  intro g _
  rw [brauer_factor g]
  exact H.mul_mem (H.mul_mem (H.mul_mem (H.pow_mem ha _) (H.pow_mem hb _))
    (H.pow_mem hc _)) (H.pow_mem hx _)

end NoetherCalogeroMoserAndBrauerObstructions

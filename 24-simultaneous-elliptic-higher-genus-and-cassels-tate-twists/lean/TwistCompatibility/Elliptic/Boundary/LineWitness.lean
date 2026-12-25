import TwistCompatibility.Elliptic.Boundary.Witness

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary
open TwistCompatibility.Upstream.Graph (Data)

def verticalPort : Ports F 1 where
  E := 0
  F := 0
  h := 0
  c := {
    toFun p := fun _ => p 0
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

theorem vertical_data : verticalPort.vertical := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro p q he
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  exact congrFun he 0

theorem vertical_code :
    ∀ x ∈ ([0,36] : Codes), ∃ p : Fin 1 → F, (p = 0 → x = 0) ∧
      verticalPort.E p = colE x ∧ verticalPort.F p = colF x ∧
      verticalPort.h p = colH x ∧ verticalPort.c p = colC x := by
  decide +kernel

variable {k : ℕ} (D : Data F k) (f : Fin k → F)

theorem lineWitness (h : ∃ i, f i ≠ 0) : Witness D f [[36]] := by
  obtain ⟨z,hz⟩ := verticalPort.line D f vertical_data h
  refine ⟨z,[36],by simp,?_⟩
  intro x hx v hE hF hs
  obtain ⟨p,h0,he,hf,hh,hc⟩ := vertical_code x hx
  have ht := hz p v ⟨hE.trans he.symm,hF.trans hf.symm⟩ (by
    intro i
    simpa only [Ports.site,Ports.input,hh,hc] using hs i)
  exact ⟨ht.1,h0 ht.2⟩

theorem emptyWitness : Witness D f [[]] :=
  avoidLinear D f [[]] [] (by simp) 0 0 0 (by unfold linearTest; decide +kernel)

end TwistCompatibility.Elliptic.Boundary

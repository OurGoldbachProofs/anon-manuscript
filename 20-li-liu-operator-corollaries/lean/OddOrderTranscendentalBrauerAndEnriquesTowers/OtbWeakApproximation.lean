import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbComparison
import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbSevenJump

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Seven
def valid (p : Z × Z) := p.1^2= -3 ∧ red p.1=2 ∧ Realized p.1 p.2
def value (p : Z × Z) : Circle := fraction 3 (invariant p.1 p.2)

theorem varying (a : Circle) : ∃ p q, valid p ∧ valid q ∧ a+value p ≠ a+value q := by
  obtain ⟨e,z,h,r,m,n,_,_,k⟩ := jump
  exact ⟨(e,z),(e,-z),⟨h,r,m⟩,⟨h,r,n⟩,fun t => k (fraction_injective 3 (add_left_cancel t))⟩

variable {X B H K : Type} [TopologicalSpace X] [AddCommGroup B] [AddCommGroup H] [Field K]

def genericWord (e x u r : K) := Cyclic.sym (r*(x+7)-e*(u+1)) r

theorem obstruction (e x u r : K) (a : r*(x+7)-e*(u+1) ≠ 0) (b : r ≠ 0)
    (G : Comparison.Odd X B H (Cyclic.Word K) (Z × Z) (genericWord e x u r) valid value) :
    addOrderOf G.beta=3 ∧ G.beta ∉ G.algebraic ∧ ¬Dense G.rational := by
  have h : (3:ℕ) • G.beta=0 := by
    apply G.faithful
    have per : (3:ℕ) • genericWord e x u r=0 := Cyclic.period a b
    rw [map_nsmul,G.atGeneric,← map_nsmul,per,map_zero,map_zero]
  obtain ⟨p,q,hp,hq,k⟩ := varying G.away
  rw [← G.evaluate p hp,← G.evaluate q hq] at k
  have na : G.beta ∉ G.algebraic := by
    intro i
    obtain ⟨c,hc⟩ := G.lattice Kummer.jTest.1 Kummer.jTest.2.1 Kummer.jTest.2.2 _ i
    have z : G.beta=(2:ℕ) • G.pull c := by
      rw [← hc,← mul_smul,show 2*32=1+21*3 by decide,add_smul,mul_smul,h,smul_zero,
        one_smul,add_zero]
    apply k
    rw [z,map_nsmul,Pi.smul_apply,Pi.smul_apply,G.fixed c (G.splice p) (G.splice q)]
  refine ⟨addOrderOf_eq_prime h (fun e' => na (e' ▸ G.algebraic.zero_mem)),na,?_⟩
  intro d
  have l : closure G.rational ⊆ {x | G.pairing G.beta x=0} := by
    apply closure_minimal _ (G.localization _)
    intro y m
    obtain ⟨f,g⟩ := G.specialize G.beta y m
    exact g.trans (Comparison.constantSum f)
  rw [d.closure_eq] at l
  exact k ((show G.pairing G.beta (G.splice p)=0 from l (Set.mem_univ _)).trans
    (show G.pairing G.beta (G.splice q)=0 from l (Set.mem_univ _)).symm)
end Seven
end OddOrderTranscendentalBrauerAndEnriquesTowers
end

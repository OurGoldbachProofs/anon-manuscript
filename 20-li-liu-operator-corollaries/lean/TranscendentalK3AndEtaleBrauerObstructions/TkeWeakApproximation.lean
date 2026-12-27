import TranscendentalK3AndEtaleBrauerObstructions.TkeLocal
import TranscendentalK3AndEtaleBrauerObstructions.TkeHilbertFormula
import TranscendentalK3AndEtaleBrauerObstructions.TkeInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TranscendentalK3AndEtaleBrauerObstructions
namespace Sextic
open Surface Comparison Hilbert
local instance fiveFact : Fact (Nat.Prime 5) := ⟨by decide⟩

def presents {F : Type} [Field F] (p : Point F) (a b : F) : Prop :=
  Chart p.x p.y p.z a b

abbrev ComparisonData (X B : Type) [TopologicalSpace X] [AddCommGroup B] :=
  Plane (Point ℚ) (Point ℚ_[5]) X B presents presents invariant symbol

variable {X B : Type} [TopologicalSpace X] [AddCommGroup B] (G : ComparisonData X B)

def TestSet : Finset ℕ := insert 5 G.support
def product (x : X) : ℤ := ∏ i ∈ TestSet G, G.sign G.alpha x i

theorem rationalProduct (q : Point ℚ) : product G (G.diagonal q) = 1 := by
  obtain ⟨a,b,h⟩ := coverage q.base
  let u : ℚˣ := h.1.unit
  let v : ℚˣ := h.2.1.unit
  have e := G.globalClass q u v h
  let S := TestSet G ∪ (places u ∪ places v)
  have inc : TestSet G ⊆ S := Finset.subset_union_left
  unfold product
  rw [Finset.prod_subset inc (fun i _ hi => G.finite _ i
    (fun m => hi (Finset.mem_insert_of_mem m)))]
  simp_rw [e]
  exact reciprocity u v S (Finset.subset_union_left.trans Finset.subset_union_right)
    (Finset.subset_union_right.trans Finset.subset_union_right)

theorem atOrigin (i : ℕ) : G.sign G.alpha (G.diagonal (origin ℚ)) i = 1 := by
  have h := G.globalClass (origin ℚ) 1 (-1) (originChart ℚ) i
  rw [h]
  have e := symbol_mul_left i 1 1 (-1)
  rw [one_mul] at e
  rcases symbol_sign i 1 (-1) with z|z
  · exact z
  rw [z] at e
  contradiction

theorem different :
    G.sign G.alpha (G.replaceAtFive (origin ℚ) (origin ℚ_[5])) 5 = 1 ∧
    G.sign G.alpha (G.replaceAtFive (origin ℚ) second) 5 = -1 := by
  constructor
  · rw [G.localClass _ _ _ _ (originChart ℚ_[5]),localValues.1,ite_eq_left rfl]
  · rw [G.localClass _ _ _ _ secondChart,localValues.2.1]
    norm_num

theorem obstructionPoint : product G (G.replaceAtFive (origin ℚ) second) = -1 := by
  unfold product
  rw [← Finset.mul_prod_erase _ _ (show 5 ∈ TestSet G by simp [TestSet]),(different G).2]
  have h : ∏ i ∈ (TestSet G).erase 5, G.sign G.alpha (G.replaceAtFive (origin ℚ) second) i = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    rw [G.away _ _ i (Finset.mem_erase.mp hi).1,atOrigin]
  rw [h,mul_one]

theorem transcendental (rank : G.rho = 1) :
    G.alpha ∉ G.algebraic ∧ 2 • G.alpha = 0 ∧ ¬DenseRange G.diagonal := by
  refine ⟨?_,?_,?_⟩
  · intro h
    have e := G.rankOne rank _ h (G.replaceAtFive (origin ℚ) (origin ℚ_[5]))
      (G.replaceAtFive (origin ℚ) second)
    rw [(different G).1,(different G).2] at e
    contradiction
  · rw [two_smul]
    exact neg_eq_iff_add_eq_zero.mp G.period
  intro dense
  have cont : Continuous (product G) := by
    unfold product
    exact continuous_finsetProd _ (fun i _ => G.continuous i)
  have e := dense.induction_on (p := fun x => product G x = 1)
    (G.replaceAtFive (origin ℚ) second) (isClosed_eq cont continuous_const) (rationalProduct G)
  rw [obstructionPoint] at e
  contradiction

end Sextic
end TranscendentalK3AndEtaleBrauerObstructions

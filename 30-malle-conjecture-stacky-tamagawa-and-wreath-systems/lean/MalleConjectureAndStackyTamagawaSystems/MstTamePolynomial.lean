import MalleConjectureAndStackyTamagawaSystems.MstStackMass

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {G : Type*} [Group G]

noncomputable def weightedMass (q : ℕ) (s : Finset (ConjClasses G)) (w : ConjClasses G → ℚ) : ℚ :=
  ∑ c ∈ s, classMass q c * w c

theorem fixedClassSum [Fintype G] (q : ℕ) (s : Finset (ConjClasses G)) (w : ConjClasses G → ℚ)
    [DecidablePred (fixedClass (G := G) q)] :
    weightedMass q s w = ∑ c ∈ s with fixedClass q c, w c := by
  rw [weightedMass, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  simp only [classMassIndicator, ite_mul, one_mul, zero_mul]

noncomputable def tameEval (q : ℕ) (s : Finset (ConjClasses G)) (w : ConjClasses G → ℕ) (X : ℚ) : ℚ :=
  weightedMass q s (fun c => X ^ w c)

theorem tameEvalFixed [Fintype G] (q : ℕ) (s : Finset (ConjClasses G)) (w : ConjClasses G → ℕ)
    (X : ℚ) [DecidablePred (fixedClass (G := G) q)] :
    tameEval q s w X = ∑ c ∈ s with fixedClass q c, X ^ w c :=
  fixedClassSum _ _ _

end MalleConjectureAndStackyTamagawaSystems

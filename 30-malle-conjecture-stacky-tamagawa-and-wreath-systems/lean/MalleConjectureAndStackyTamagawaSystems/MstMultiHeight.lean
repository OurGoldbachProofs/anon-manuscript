import MalleConjectureAndStackyTamagawaSystems.MstTamePolynomial

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {G I : Type*} [Group G] [Fintype I]

noncomputable def sectorMonomial (w : ConjClasses G → I → ℕ) (X : I → ℚ) (c : ConjClasses G) : ℚ :=
  ∏ i, X i ^ w c i

theorem sectorSpecialize (w : ConjClasses G → I → ℕ) (X : ℚ) (a : I → ℕ) (c : ConjClasses G) :
    sectorMonomial w (fun i => X ^ a i) c = X ^ ∑ i, a i * w c i := by
  simp only [sectorMonomial, ← pow_mul, Finset.prod_pow_eq_pow_sum]

theorem multiToSingle (q : ℕ) (s : Finset (ConjClasses G)) (w : ConjClasses G → I → ℕ)
    (X : ℚ) (a : I → ℕ) :
    weightedMass q s (sectorMonomial w (fun i => X ^ a i)) =
      tameEval q s (fun c => ∑ i, a i * w c i) X := by
  unfold tameEval
  congr 1
  funext c
  exact sectorSpecialize w X a c

end MalleConjectureAndStackyTamagawaSystems

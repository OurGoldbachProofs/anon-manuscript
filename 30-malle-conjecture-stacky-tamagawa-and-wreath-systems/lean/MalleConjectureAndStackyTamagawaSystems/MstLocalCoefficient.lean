import MalleConjectureAndStackyTamagawaSystems.MstTamePolynomial

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {G : Type*} [Group G]

noncomputable def massCoeff (q : ℕ) (s : Finset (ConjClasses G)) (w : ConjClasses G → ℕ) (d : ℕ) : ℚ :=
  ∑ c ∈ s with w c = d, classMass q c

theorem localCoefficient [Fintype G] (q : ℕ) (s : Finset (ConjClasses G))
    (w : ConjClasses G → ℕ) (d : ℕ) [DecidablePred (fixedClass (G := G) q)] :
    massCoeff q s w d = ((s.filter fun c => w c = d ∧ fixedClass q c).card : ℚ) := by
  unfold massCoeff
  simp only [classMassIndicator, ← Finset.sum_filter, Finset.filter_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one]

theorem belowMinimum (q : ℕ) (s : Finset (ConjClasses G))
    (w : ConjClasses G → ℕ) (m d : ℕ) (hm : ∀ c ∈ s, m ≤ w c) (hd : d < m) :
    massCoeff q s w d = 0 := by
  have e : s.filter (fun c => w c = d) = ∅ := by
    ext c
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
    exact fun ⟨hc,e⟩ => (not_le.mpr hd) (e ▸ hm c hc)
  rw [massCoeff,e,Finset.sum_empty]

end MalleConjectureAndStackyTamagawaSystems

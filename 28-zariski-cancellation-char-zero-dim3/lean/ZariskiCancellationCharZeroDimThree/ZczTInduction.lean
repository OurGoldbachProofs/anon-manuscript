import ZariskiCancellationCharZeroDimThree.ZczTBase

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Rees

noncomputable section

variable (k : Type) [Field k]

/-- Generator induction for a hypersurface. -/
theorem inductionHyp {σ : Type} (h : MvPolynomial σ k)
    (motive : Charts.Hyp h → Prop)
    (hC : ∀ a : k, motive (algebraMap k _ a))
    (hX : ∀ i : σ, motive (Charts.coord h i))
    (hadd : ∀ a b, motive a → motive b → motive (a + b))
    (hmul : ∀ a b, motive a → motive b → motive (a * b))
    (r : Charts.Hyp h) : motive r := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (Ideal.span {h}) r
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes]; exact hC a
  | add p q hp hq => rw [map_add]; exact hadd _ _ hp hq
  | mul_X p i hp => rw [map_mul]; exact hmul _ _ hp (hX i)

theorem inductionR (motive : R k → Prop) (hC : ∀ a : k, motive (algebraMap k _ a))
    (hP : motive (P k)) (hX : motive (X k)) (hY : motive (Y k))
    (hZ : motive (Z k)) (hT : motive (T k))
    (hadd : ∀ a b, motive a → motive b → motive (a + b))
    (hmul : ∀ a b, motive a → motive b → motive (a * b)) (r : R k) : motive r := by
  refine inductionHyp k (eqR k) motive hC ?_ hadd hmul r
  intro i
  fin_cases i
  · exact hP
  · exact hX
  · exact hY
  · exact hZ
  · exact hT

theorem inductionB (motive : B k → Prop) (hC : ∀ a : k, motive (algebraMap k _ a))
    (hx : motive (x k)) (hy : motive (y k)) (hz : motive (z k)) (ht : motive (t k))
    (hadd : ∀ a b, motive a → motive b → motive (a + b))
    (hmul : ∀ a b, motive a → motive b → motive (a * b)) (r : B k) : motive r := by
  refine inductionHyp k (eqB k) motive hC ?_ hadd hmul r
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz
  · exact ht

end

end ZariskiCancellationCharZeroDimThree.Rees

import ZariskiCancellationCharZeroDimThree.ZczKEquation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Cubic

noncomputable section

variable {k : Type} [CommRing k]

theorem induction (P : A k → Prop) (hc : ∀ a : k, P (algebraMap k (A k) a))
    (hadd : ∀ a b, P a → P b → P (a+b)) (hmul : ∀ a b, P a → P b → P (a*b))
    (hx : P (x k)) (hy : P (y k)) (hz : P (z k)) (ht : P (t k)) (hw : P (w k))
    (a : A k) : P a := by
  have hb : ∀ i, P (Charts.base (eqn k) i) := by
    intro i
    fin_cases i
    · exact hx
    · change P (Charts.base (eqn k) 1)
      simpa only [z, map_neg, map_one, neg_mul_neg, one_mul] using hmul _ _ (hc (-1)) hz
    · exact hy
    · exact ht
  induction a using Polynomial.induction_on' with
  | add p q hp hq => exact hadd p q hp hq
  | monomial n b =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    apply hmul
    · obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective k (Ideal.span {eqn k}) b
      let g : MvPolynomial (Fin 4) k →ₐ[k] A k :=
        Polynomial.CAlgHom.comp (Ideal.Quotient.mkₐ k (Ideal.span {eqn k}))
      change P (g p)
      induction p using MvPolynomial.induction_on with
      | C a => rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes]; exact hc a
      | add p q hp hq => rw [map_add]; exact hadd _ _ hp hq
      | mul_X p i hp => rw [map_mul]; exact hmul _ _ hp (hb i)
    · induction n with
      | zero => simpa only [map_one, pow_zero] using hc 1
      | succ n ih => rw [pow_succ]; exact hmul _ _ ih hw

theorem Dies.add {R : Type} [CommRing R] [Algebra k R] {D : Vec k R} {a b : R}
    (ha : Dies D a) (hb : Dies D b) : Dies D (a+b) := lnd_add_killed ha hb

theorem Dies.mul {R : Type} [CommRing R] [Algebra k R] {D : Vec k R} {a b : R}
    (ha : Dies D a) (hb : Dies D b) : Dies D (a*b) := lnd_mul_killed ha hb

theorem lndCriterion (D : Vec k (A k)) (hx : Dies D (x k)) (hy : Dies D (y k))
    (hz : Dies D (z k)) (ht : Dies D (t k)) (hw : Dies D (w k)) : IsLND (k := k) (A := A k) D :=
  induction (Dies D) (fun a => ⟨1,D.map_algebraMap a⟩) (fun _ _ => Dies.add)
    (fun _ _ => Dies.mul) hx hy hz ht hw

end

end ZariskiCancellationCharZeroDimThree.Cubic

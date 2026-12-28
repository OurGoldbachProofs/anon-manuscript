import ZariskiCancellationCharZeroDimThree.ZczDRegular

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Danielewski

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable [CharZero k] [IsDomain A] {F : kˣ → Derivation k A A}

theorem limitValue_add (h : Regular F) (a b : A) :
    limitValue h (a+b) = limitValue h a + limitValue h b := by
  obtain ⟨p, hp⟩ := h a
  obtain ⟨q, hq⟩ := h b
  have e : ∀ t, (p+q).eval (scalar A t) = F t (a+b) :=
    fun t => by rw [Polynomial.eval_add, hp, hq, map_add]
  rw [limitValue_eq h e, limitValue_eq h hp, limitValue_eq h hq, Polynomial.eval_add]

theorem limitValue_smul (h : Regular F) (c : k) (a : A) :
    limitValue h (c • a) = c • limitValue h a := by
  obtain ⟨p, hp⟩ := h a
  have e : ∀ t, (Polynomial.C (algebraMap k A c)*p).eval (scalar A t) = F t (c • a) :=
    fun t => by rw [Polynomial.eval_mul, Polynomial.eval_C, hp, Derivation.map_smul,
      Algebra.smul_def]
  rw [limitValue_eq h e, limitValue_eq h hp, Polynomial.eval_mul, Polynomial.eval_C,
    Algebra.smul_def]

theorem limitValue_mul (h : Regular F) (a b : A) :
    limitValue h (a*b) = a • limitValue h b + b • limitValue h a := by
  obtain ⟨p, hp⟩ := h a
  obtain ⟨q, hq⟩ := h b
  have e : ∀ t, (Polynomial.C a*q+Polynomial.C b*p).eval (scalar A t) = F t (a*b) :=
    fun t => by simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      hp, hq, Derivation.leibniz, smul_eq_mul]
  rw [limitValue_eq h e, limitValue_eq h hp, limitValue_eq h hq]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, smul_eq_mul]

def limitDerivation (h : Regular F) : Derivation k A A :=
  Derivation.mk'
    { toFun := limitValue h
      map_add' := limitValue_add h
      map_smul' := limitValue_smul h }
    (limitValue_mul h)

theorem limitDerivation_eval (h : Regular F) {a : A} {p : Polynomial A}
    (hp : ∀ t, p.eval (scalar A t) = F t a) :
    limitDerivation h a = p.eval 0 := limitValue_eq h hp

theorem remove_parameter (h : Regular F) {a : A} (hz : limitDerivation h a = 0)
    {g : kˣ → A} (hg : ∀ t, F t a = scalar A t * g t) : Extends g := by
  obtain ⟨p, hp⟩ := h a
  have hd : Polynomial.X ∣ p := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, ← limitDerivation_eval h hp]
    exact hz
  obtain ⟨q, rfl⟩ := hd
  refine ⟨q, fun t => (scalar_unit A t).mul_left_cancel ?_⟩
  have he := hp t
  rw [Polynomial.eval_mul, Polynomial.eval_X] at he
  exact he.trans (hg t)

end ZariskiCancellationCharZeroDimThree.Danielewski

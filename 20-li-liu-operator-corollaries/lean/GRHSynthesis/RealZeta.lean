module

/- Uses the ideal convolution and prime-symbol conventions of GRHApex (Apache-2.0). -/
public import GRHSynthesis.RealUnits
public import GRHApex.ImaginaryQuadratic

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesis
noncomputable section
open GRHApex GRHPillars GRHDeep NumberField NumberField.InfinitePlace NumberField.Units Real

namespace RQ

theorem even_character (m : ℕ) [NeZero (4*m)] (hs : ¬IsSquare (m:ℤ))
    (hf : Squarefree (m:ℤ)) :
    ∃ χ : DirichletCharacter ℂ (4*m), χ ≠ 1 ∧
      ∀ p : ℕ, p.Prime → χ p = (primeSymbol (↑(4*m:ℕ)) p : ℂ) := by
  have : NeZero (4 * (m:ℤ).natAbs) := ⟨by simpa using (NeZero.ne (4*m))⟩
  obtain ⟨n,ho,he⟩ := Symbol.witness_squarefree (Int.squarefree_natAbs.mpr hf) hs
  refine ⟨Symbol.character (m:ℤ),Symbol.nonprincipal_of_negative _ ho he,?_⟩
  intro p hp
  rw [Symbol.character_nat,Symbol.oddValue,primeSymbol]
  rcases eq_or_ne p 2 with rfl | h
  · rw [ite_eq_right (by decide : ¬Odd (2:ℕ)), ite_eq_left rfl,
      ZMod.χ₈_int_eq_if_mod_eight, ite_eq_left (by omega), Int.cast_zero]
  · have hop := hp.odd_of_ne_two h
    rw [ite_eq_left hop, ite_eq_right h, Nat.cast_mul, Nat.cast_ofNat,
      jacobiSym.mul_left, jacobiSym.at_four hop, one_mul]

theorem character_exists (d : ℕ) [NeZero d] (hd : Int.IsFundamentalDiscr (d:ℤ)) (hn : 1 < d) :
    ∃ χ : DirichletCharacter ℂ d, χ ≠ 1 ∧
      ∀ p : ℕ, p.Prime → χ p = (primeSymbol (d:ℤ) p : ℂ) := by
  have hs := mt Int.isSquare_natCast_iff.mp (nonsquare hd hn)
  rcases Int.isFundamentalDiscr_iff_squarefree.mp hd with ⟨hm,hf⟩|⟨hm,hf,_⟩
  · have h4 : d % 4 = 1 := by omega
    have ho : Odd d := Nat.odd_iff.mpr (by omega)
    refine ⟨IQ.jacobiCharacter d, ?_, ?_⟩
    · obtain ⟨n,hno,he⟩ := Symbol.witness_squarefree (Int.squarefree_natAbs.mpr hf) hs
      have hv := IQ.jacobiCharacter_int (d := d) n
      rw [Int.cast_natCast,jacobiSym.quadratic_reciprocity_one_mod_four' hno h4,he] at hv
      intro h
      have hu := MulChar.apply_ne_zero_iff.mp (show IQ.jacobiCharacter d n ≠ 0 by
        rw [hv]; norm_num)
      rw [h,MulChar.one_apply hu] at hv
      norm_num at hv
    · intro p hp
      rw [← Int.cast_natCast (R := ZMod d), IQ.jacobiCharacter_int, primeSymbol]
      rcases eq_or_ne p 2 with rfl | h
      · rw [ite_eq_left rfl,Nat.cast_ofNat,jacobiSym.at_two ho,Int.cast_natCast]
      · rw [ite_eq_right h,jacobiSym.quadratic_reciprocity_one_mod_four' (hp.odd_of_ne_two h) h4]
  · obtain ⟨m,rfl⟩ := Nat.dvd_of_mod_eq_zero (show d % 4 = 0 by omega)
    apply even_character m
    · rintro ⟨a,ha⟩
      exact hs ⟨2*a,by push_cast; rw [ha]; ring⟩
    · rwa [show (↑(4*m:ℕ):ℤ) / 4 = m by omega] at hf

end RQ

variable (d : ℕ) [NeZero d] (hd : Int.IsFundamentalDiscr (d:ℤ)) (hn : 1 < d)

/-- Ideal-norm zeta, including the supplementary law at two. -/
theorem fundamental_zeta :
    ∃ χ : DirichletCharacter ℂ d, χ ≠ 1 ∧
      (∀ p : ℕ, p.Prime → χ p = (primeSymbol (d:ℤ) p : ℂ)) ∧
      (∀ s : ℂ, 1 < s.re →
        dedekindZeta (RealField d hd hn) s = riemannZeta s * χ.LFunction s) ∧
      χ.LFunction 1 = (dedekindZeta_residue (RealField d hd hn) : ℂ) := by
  obtain ⟨χ,hχ,he⟩ := RQ.character_exists d hd hn
  have hf := quadratic_zeta_eq _ (real_degree d hd hn) χ (by rw [real_discriminant]; exact he)
  exact ⟨χ,hχ,he,hf,residue_L_one _ χ hχ hf⟩

theorem regulator_formula (χ : DirichletCharacter ℂ d)
    (hc : χ.LFunction 1 = (dedekindZeta_residue (RealField d hd hn) : ℂ)) :
    (classNumber (RealField d hd hn) : ℝ) * regulator (RealField d hd hn) =
      √(d:ℝ) / 2 * ‖χ.LFunction 1‖ := by
  have h := real_degree d hd hn
  rw [hc,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (dedekindZeta_residue_pos _),
    dedekindZeta_residue_def, IsTotallyReal.nrComplexPlaces_eq_zero,
    ← IsTotallyReal.finrank, h, real_discriminant, RQ.torsion_two _ h]
  have := NeZero.pos d
  push_cast
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  field_simp

/-- Ordinary class number and a fundamental unit of absolute value greater than one. -/
theorem real_class_number_formula :
    let K := RealField d hd hn
    ∃ (χ : DirichletCharacter ℂ d) (w : InfinitePlace K) (i : Fin (rank K)) (u : (𝓞 K)ˣ),
      χ ≠ 1 ∧ (∀ p : ℕ, p.Prime → χ p = (primeSymbol (d:ℤ) p : ℂ)) ∧
      (u = fundSystem K i ∨ u = (fundSystem K i)⁻¹) ∧ 1 < w (u : K) ∧
      regulator K = log (w (u : K)) ∧
      2 * (classNumber K : ℝ) * log (w (u : K)) = √(d:ℝ) * (χ.LFunction 1).re := by
  obtain ⟨χ,hχ,hc,_,hr⟩ := fundamental_zeta d hd hn
  obtain ⟨w,i,u,he,hu,hlog⟩ := RQ.fundamental_unit _ (real_degree d hd hn)
  refine ⟨χ,w,i,u,hχ,hc,he,hu,hlog,?_⟩
  have hs := regulator_formula d hd hn χ hr
  rw [hr, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (dedekindZeta_residue_pos _)] at hs
  rw [← hlog,hr,Complex.ofReal_re]
  linarith only [hs]

theorem real_class_number_bounds (hg : PrimitiveGRH) :
    let K := RealField d hd hn
    let l := log (log (3 * (d:ℝ)))
    (1 / (400*l) ≤ dedekindZeta_residue K ∧ dedekindZeta_residue K ≤ 400*l) ∧
      √(d:ℝ) / (800*l) ≤ (classNumber K : ℝ) * regulator K ∧
      (classNumber K : ℝ) * regulator K ≤ 200 * √(d:ℝ) * l := by
  obtain ⟨χ,hχ,_,_,hr⟩ := fundamental_zeta d hd hn
  have ha := GRHDeepExt.littlewood_explicit χ hg hn hχ
  have hs := regulator_formula d hd hn χ hr
  rw [hr,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (dedekindZeta_residue_pos _)] at ha hs
  refine ⟨ha,?_⟩
  rw [hs]
  exact ⟨le_trans (by apply le_of_eq; ring) (mul_le_mul_of_nonneg_left ha.1
    (by positivity : 0 ≤ √(d:ℝ) / 2)),
    (mul_le_mul_of_nonneg_left ha.2 (by positivity : 0 ≤ √(d:ℝ) / 2)).trans_eq (by ring)⟩

end
end GRHSynthesis

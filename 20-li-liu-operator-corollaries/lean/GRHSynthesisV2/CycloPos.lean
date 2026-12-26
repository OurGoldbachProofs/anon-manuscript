module

public import GRHSynthesis.OddValue
public import GRHSynthesis.CyclotomicResidue
public import GRHPillars.OneValue

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

namespace GRHSynthesisV2
noncomputable section
open NumberField DirichletCharacter GRHSynthesis GRHPillars Finset Filter
open scoped Classical Topology ComplexConjugate

def oddCharacters (q : ℕ) [NeZero q] : Finset (DirichletCharacter ℂ q) :=
  univ.filter (fun χ => χ.Odd)

variable {q : ℕ} [NeZero q]

namespace Minus

theorem odd_card (hq : 2 < q) : (oddCharacters q).card = q.totient / 2 := by
  have : Fact (2 < q) := ⟨hq⟩
  have he (χ : DirichletCharacter ℂ q) :
      χ (-1) = 1 - 2*(if χ.Odd then (1:ℂ) else 0) := by
    rcases χ.even_or_odd with h|h
    · rw [ite_eq_right (fun ho => DirichletCharacter.Odd.not_even χ ho h),mul_zero,sub_zero]
      exact h
    · rw [ite_eq_left h,show χ (-1) = -1 from h]; ring
  have h := sum_characters_eq_zero ℂ (ZMod.neg_one_ne_one (n := q))
  simp_rw [he] at h
  rw [sum_sub_distrib,← mul_sum,sum_boole,sum_const,card_univ,nsmul_eq_mul,mul_one,
    ← Nat.card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity,sub_eq_zero] at h
  have hh : q.totient = 2 * (oddCharacters q).card := by unfold oddCharacters; exact_mod_cast h
  omega

theorem inverse (χ : DirichletCharacter ℂ q) (x : ZMod q) :
    χ⁻¹ x = conj (χ x) := by
  by_cases hu : IsUnit x
  · apply mul_left_cancel₀ (MulChar.apply_ne_zero_iff.mpr hu : χ x ≠ 0)
    rw [← MulChar.mul_apply,mul_inv_cancel,MulChar.one_apply hu, Complex.mul_conj',
      show ‖χ x‖ = 1 from χ.unit_norm_eq_one hu.unit]
    simp
  · rw [χ.map_nonunit hu, χ⁻¹.map_nonunit hu, map_zero]

theorem mem_inv {χ : DirichletCharacter ℂ q} (h : χ ∈ oddCharacters q) :
    χ⁻¹ ∈ oddCharacters q := by
  have hχ : χ (-1) = -1 := (mem_filter.mp h).2
  exact mem_filter.mpr ⟨mem_univ _,show χ⁻¹ (-1) = -1 by rw [inverse,hχ,map_neg,map_one]⟩

theorem ne_one {χ : DirichletCharacter ℂ q} (h : χ ∈ oddCharacters q) : χ ≠ 1 :=
  fun e => DirichletCharacter.Odd.not_even χ (mem_filter.mp h).2 (e.symm ▸ even_one)

theorem conj_one {χ : DirichletCharacter ℂ q} (h : χ ≠ 1) :
    χ⁻¹.LFunction 1 = conj (χ.LFunction 1) := by
  have hc : Tendsto Complex.ofReal (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
    simpa using (Complex.continuous_ofReal.tendsto 1).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 1))
  have h₁ := ((differentiable_LFunction h).continuous.tendsto 1).comp hc
  have h₂ := ((differentiable_LFunction (inv_ne_one.mpr h)).continuous.tendsto 1).comp hc
  refine tendsto_nhds_unique h₂ (((Complex.continuous_conj.tendsto _).comp h₁).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hs : 1 < (x:ℂ).re := hx
  simp only [Function.comp_apply,LFunction_eq_LSeries _ hs,LSeries,Complex.conj_tsum]
  apply tsum_congr
  intro n
  rw [LSeries.term_def,LSeries.term_def]
  split
  · exact map_zero _
  · rw [map_div₀,inverse,← Complex.ofReal_natCast,← Complex.ofReal_cpow (Nat.cast_nonneg _),
      Complex.conj_ofReal]

/-- Inverse pairs give squared moduli. A singleton is a real character,
where positivity follows from nonnegative zeta-product coefficients. -/
theorem product_norm (S : Finset (DirichletCharacter ℂ q)) (ho : ∀ χ ∈ S, χ ≠ 1)
    (hs : ∀ χ ∈ S, χ⁻¹ ∈ S) :
    (∏ χ ∈ S, χ.LFunction 1) = (‖∏ χ ∈ S, χ.LFunction 1‖ : ℂ) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|⟨χ,hχ⟩
    · simp [h]
    by_cases hc : χ⁻¹ = χ
    · have hi := ih _ (erase_ssubset hχ) (fun _ h => ho _ ((mem_erase.mp h).2)) (by
        intro ψ hψ
        obtain ⟨hne,hmem⟩ := mem_erase.mp hψ
        exact mem_erase.mpr ⟨fun h => hne (inv_injective (h.trans hc.symm)),hs _ hmem⟩)
      have hr : ∀ a, (χ a).im = 0 := fun a =>
        Complex.conj_eq_iff_im.mp ((inverse χ a).symm.trans (by rw [hc]))
      have hv := AtOne.real_value χ (ho χ hχ) hr
      rw [← prod_erase_mul S (fun ψ => ψ.LFunction 1) hχ,norm_mul,Complex.ofReal_mul]
      exact congrArg₂ (· * ·) hi hv
    · have hχ' := mem_erase.mpr ⟨hc,hs χ hχ⟩
      have hi := ih _ (ssubset_trans (erase_ssubset hχ') (erase_ssubset hχ))
        (fun _ h => ho _ ((mem_erase.mp (mem_erase.mp h).2).2)) (by
          intro ψ hψ
          obtain ⟨hn,hψ⟩ := mem_erase.mp hψ
          obtain ⟨hne,hmem⟩ := mem_erase.mp hψ
          exact mem_erase.mpr ⟨fun h => hne (inv_injective h), mem_erase.mpr
            ⟨fun h => hn (inv_injective (h.trans (inv_inv _).symm)),hs _ hmem⟩⟩)
      rw [← prod_erase_mul S (fun ψ => ψ.LFunction 1) hχ,
        ← prod_erase_mul (S.erase χ) (fun ψ => ψ.LFunction 1) hχ',
        mul_assoc,mul_comm _ (χ.LFunction 1),conj_one (ho χ hχ),Complex.mul_conj',
        norm_mul,Complex.ofReal_mul,norm_pow, Complex.norm_of_nonneg (norm_nonneg _),
        Complex.ofReal_pow]
      exact congrArg (· * _) hi

theorem product_real (S : Finset (DirichletCharacter ℂ q)) (ho : S ⊆ oddCharacters q)
    (hs : ∀ χ ∈ S, χ⁻¹ ∈ S) :
    (∏ χ ∈ S, χ.LFunction 1) = (‖∏ χ ∈ S, χ.LFunction 1‖ : ℂ) :=
  product_norm S (fun _ h => ne_one (ho h)) hs

end Minus

open scoped ComplexOrder in
theorem odd_L_product_pos (q : ℕ) [NeZero q] :
    0 < ∏ χ ∈ oddCharacters q, χ.LFunction 1 := by
  have hn : (∏ χ ∈ oddCharacters q, χ.LFunction 1) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun χ h => χ.LFunction_apply_one_ne_zero (Minus.ne_one h))
  rw [Minus.product_real _ (Subset.refl _) (fun _ h => Minus.mem_inv h)]
  exact Complex.zero_lt_real.mpr (norm_pos_iff.mpr hn)

end
end GRHSynthesisV2

module

public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesis.Cyclo
noncomputable section
open DirichletCharacter Finset Complex
open scoped Classical

variable {p m q : ℕ} [NeZero q]

/-- At a ramified prime the surviving primitive factors are indexed
exactly once by characters of the prime-to-p part of the level. -/
theorem remove_ramification (hp : p.Prime) (hm : m = q / p ^ q.factorization p) (z : ℂ) :
    (∏ χ : DirichletCharacter ℂ q, (1 - χ.primitiveCharacter p * z)⁻¹) =
      ∏ ψ : DirichletCharacter ℂ m, (1 - ψ p * z)⁻¹ := by
  have hd : m ∣ q := hm.symm ▸ Nat.ordCompl_dvd q p
  have hc : p.Coprime m := hm.symm ▸ Nat.coprime_ordCompl hp (NeZero.ne q)
  let g := changeLevel (R := ℂ) hd
  let f := fun χ : DirichletCharacter ℂ q => (1 - χ.primitiveCharacter p * z)⁻¹
  have hi := changeLevel_injective (R := ℂ) hd
  have ht : ∏ χ ∈ univ.image g, f χ = ∏ χ, f χ := by
    refine prod_subset (subset_univ _) fun χ _ h => ?_
    have he : χ.primitiveCharacter p = 0 := by
      by_contra hn
      have hdvd : χ.conductor ∣ m := by
        rw [hm]
        apply Nat.dvd_ordCompl_of_dvd_not_dvd χ.conductor_dvd_level
        exact hp.coprime_iff_not_dvd.mp ((ZMod.isUnit_iff_coprime _ _).mp
          (MulChar.apply_ne_zero_iff.mp hn))
      apply h
      refine mem_image.mpr ⟨changeLevel hdvd χ.primitiveCharacter,mem_univ _,?_⟩
      rw [show g = changeLevel (R := ℂ) hd from rfl,← changeLevel_trans,changeLevel_primitiveCharacter]
    simp [f,he]
  change ∏ χ, f χ = _
  rw [← ht,prod_image hi.injOn]
  refine prod_congr rfl fun ψ _ => ?_
  unfold f
  rw [← Int.cast_natCast (R := ZMod (changeLevel hd ψ).conductor),
    primitiveCharacter_changeLevel_apply,primitiveCharacter_apply_of_isCoprime _
      (Nat.isCoprime_iff_coprime.mpr hc),Int.cast_natCast]

theorem order_pos (hc : p.Coprime m) : 0 < orderOf (p : ZMod m) := by
  rw [← ZMod.coe_unitOfCoprime p hc, ← Units.coeHom_apply,
    orderOf_injective _ Units.coeHom_injective]
  exact orderOf_pos _

/-- The local identity follows by sorting the Taylor series by multiples
of the residue degree. It also holds at level one. -/
theorem orthogonal_factor [NeZero m] {g : ℕ} (hc : p.Coprime m)
    (hg : g * orderOf (p : ZMod m) = m.totient) {z : ℂ} (hz : ‖z‖ < 1) :
    (∏ χ : DirichletCharacter ℂ m, (1 - χ p * z)⁻¹) =
      ((1 - z ^ orderOf (p : ZMod m))⁻¹) ^ g := by
  let f := orderOf (p : ZMod m)
  have hf : 0 < f := order_pos hc
  have hz' (χ : DirichletCharacter ℂ m) : ‖χ p * z‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans_lt hz
  have hl := hasSum_sum (s := univ) (fun χ _ => hasSum_taylorSeries_neg_log (hz' χ))
  have hh := hasSum_taylorSeries_neg_log (z := z^f)
    (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz hf.ne')
  have hi : Function.Injective (fun n : ℕ => f*n) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hf h
  let A (n : ℕ) := ∑ χ : DirichletCharacter ℂ m, (χ p * z)^n / n
  have ha (n : ℕ) : A n = (if f ∣ n then (m.totient:ℂ) else 0) * z^n / n := by
    unfold A f
    simp_rw [mul_pow,← map_pow]
    rw [← sum_div,← sum_mul, sum_characters_eq]
    simp only [orderOf_dvd_iff_pow_eq_one]
  have hzero (n : ℕ) (hn : n ∉ Set.range (fun k : ℕ => f*k)) : A n = 0 := by
    have h : ¬f ∣ n := fun ⟨k,hk⟩ => hn ⟨k,hk.symm⟩
    simp [ha,h]
  have hright : HasSum A ((g:ℂ) * -log (1-z^f)) := by
    apply (hi.hasSum_iff hzero).mp
    refine (hh.mul_left (g:ℂ)).congr_fun fun n => ?_
    rw [Function.comp_apply,ha,ite_eq_left (dvd_mul_right f n), ← hg]
    change (↑(g*f:ℕ):ℂ) * z^(f*n) / ↑(f*n:ℕ) = _
    rw [Nat.cast_mul,Nat.cast_mul,← pow_mul]
    have hn : (f:ℂ) ≠ 0 := by exact_mod_cast hf.ne'
    rw [div_mul_eq_div_div, mul_right_comm, mul_div_cancel_right₀ _ hn, mul_div_assoc]
  have he := congrArg Complex.exp (hl.unique hright)
  rw [Complex.exp_sum, Complex.exp_nat_mul, Complex.exp_neg,
    Complex.exp_log (sub_ne_zero.mpr (ne_of_apply_ne norm
      (by rw [norm_one,norm_pow]; exact (pow_lt_one₀ (norm_nonneg z) hz hf.ne').ne')))] at he
  refine Eq.trans ?_ he
  refine prod_congr rfl fun χ _ => ?_
  rw [Complex.exp_neg, Complex.exp_log (sub_ne_zero.mpr (ne_of_apply_ne norm
    (by rw [norm_one]; exact (hz' χ).ne')))]

end
end GRHSynthesis.Cyclo

import RotaLorentzianAndAbsorption.RlaIntersection
import RotaLorentzianAndAbsorption.RlaTransversal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace RotaLorentzianAndAbsorption

variable {I : Type} [DecidableEq I] [Fintype I]
variable (M : RankMat (I × I))

def Fractional : Prop :=
  ∃ w : Finset (I × I) → ℚ, (∀ T, 0 ≤ w T) ∧
    (∀ T, w T ≠ 0 → Common M Prod.fst T) ∧
    ∑ T, w T = (Fintype.card I : ℚ) ∧
    ∀ e, ∑ T, w T * bit T e = 1

theorem rowFibre (i : I) : fibre (Prod.fst : I × I → I) i = row i := by
  ext ⟨a,b⟩
  simp [fibre,row,eq_comm]

theorem squareDensity (hm : Square M) (S : Finset (I × I)) :
    S.card ≤ Fintype.card I * M.r S := by
  have hc : S.card = ∑ i : I, (S.filter fun a => a.1 = i).card :=
    Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (fun _ _ => Finset.mem_univ _)
  rw [hc]
  calc
    _ ≤ ∑ _i : I, M.r S := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      have hsub : (S.filter fun a => a.1 = i) ⊆ row i := by
        rintro ⟨j,k⟩ h
        have he : j = i := (Finset.mem_filter.mp h).2
        exact he ▸ rowMem j k
      rw [← independentSubset M hsub ((hm.2 i).trans (rowCard i).symm)]
      exact M.mono (Finset.filter_subset _ _)
    _ = _ := by simp

theorem uniformMix (hm : Square M) (hn : 0 < Fintype.card I) :
    Mix M Prod.fst (fun _ => 1 / (Fintype.card I : ℚ)) := by
  have hq : 0 < (Fintype.card I : ℚ) := by exact_mod_cast hn
  apply intersectionMix
  refine ⟨⟨?_, fun S => ?_⟩,fun j => ?_⟩
  · unfold Tight
    rw [hm.1, Finset.sum_const,Finset.card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul]
    field_simp
  · rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ hq,mul_comm]
    exact_mod_cast squareDensity M hm S
  rw [rowFibre, Finset.sum_const,rowCard,nsmul_eq_mul]
  field_simp

theorem fractionalRota (hm : Square M) (hn : 0 < Fintype.card I) : Fractional M := by
  obtain ⟨w,hp,hc,hs,he⟩ := uniformMix M hm hn
  have hq : 0 < (Fintype.card I : ℚ) := by exact_mod_cast hn
  refine ⟨fun T => (Fintype.card I : ℚ)*w T,
    fun T => mul_nonneg hq.le (hp T), fun T h => hc T (right_ne_zero_of_mul h), ?_, ?_⟩
  · rw [← Finset.mul_sum, hs, mul_one]
  intro e
  simp only [mul_assoc,← Finset.mul_sum,he]
  field_simp

theorem packingUpper (w : Finset (I × I) → ℚ)
    (hc : ∀ T, w T ≠ 0 → Common M Prod.fst T)
    (he : ∀ e, ∑ T, w T * bit T e ≤ 1) (i : I) :
    ∑ T, w T ≤ (Fintype.card I : ℚ) := by
  have h : ∀ T, ∑ e ∈ row i, w T * bit T e = w T := by
    intro T
    by_cases hw : w T = 0
    · simp [hw]
    rw [← Finset.mul_sum,bitCount,← rowFibre,(hc T hw).2.2 i]
    simp
  calc
    _ = ∑ T, ∑ e ∈ row i, w T * bit T e := Finset.sum_congr rfl (fun T _ => (h T).symm)
    _ = ∑ e ∈ row i, ∑ T, w T * bit T e := Finset.sum_comm
    _ ≤ ∑ _e ∈ row i, (1 : ℚ) := Finset.sum_le_sum (fun e _ => he e)
    _ = _ := by simp [rowCard]

end RotaLorentzianAndAbsorption

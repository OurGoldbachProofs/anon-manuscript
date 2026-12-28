import ZariskiCancellationCharZeroDimThree.ZczWParity
import ZariskiCancellationCharZeroDimThree.ZczTInvariant
import ZariskiCancellationCharZeroDimThree.ZczTCubicDomain
import ZariskiCancellationCharZeroDimThree.ZczUNonpolynomial
import ZariskiCancellationCharZeroDimThree.ZczULower
import ZariskiCancellationCharZeroDimThree.ZczVLift

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Rees

noncomputable section

variable {k : Type} [Field k] [CharZero k]
variable {D : Derivation k (Cubic.Three k) (Cubic.Three k)}
variable {E : Derivation k (R k) (R k)} {e : ℕ}

theorem clear_factor (he : Rescale e D E) (h : IsLND E) (a : R k) : P k ∣ E a := by
  have h0 : ∀ r, spec k r = 0 → spec k (E r) = 0 := by
    intro r hr
    obtain ⟨b,rfl⟩ := (spec_ker k r).mp hr
    rw [E.leibniz, rescale_P he, smul_zero, add_zero, smul_eq_mul, map_mul, spec_P, zero_mul]
  obtain ⟨F,hf,hs⟩ := descend_lnd h (spec k) (spec_surj k) h0
  rw [← spec_ker, hs]
  exact cusp_limit he hf hs _

theorem lower_order (he : Rescale (e+1) D E) (h : IsLND E) :
    ∃ F, IsLND F ∧ Rescale e D F := by
  let : IsDomain (R k) := domainR k
  obtain ⟨F,hf,eq⟩ := lower_lnd h (P_ne k) (rescale_P he) (clear_factor he h)
  refine ⟨F,hf,fun u a => ?_⟩
  have ht := he u a
  rw [eq, map_mul, atUnit_P, pow_succ', mul_assoc] at ht
  exact (IsUnit.map (algebraMap k (Cubic.Three k)) u.isUnit).mul_right_inj.mp ht

theorem russell_axis {k : Type} [Field k] [CharZero k]
    {D : Derivation k (Cubic.Three k) (Cubic.Three k)} (hd : IsLND D) : D (X₀ k) = 0 := by
  let : IsDomain (Cubic.Three k) := domainCubic k
  let : CharZero (Cubic.Three k) := Algebra.charZero_of_charZero k _
  obtain ⟨e,E,h,he⟩ := exists_lift hd
  change Rescale e D E at he
  induction e generalizing E with
  | succ e ih =>
    obtain ⟨G,hg,hr⟩ := lower_order he h
    exact ih G hg hr
  | zero =>
    have ht := map_dvd (atUnit k 1) (rescale_bottom he)
    rw [he, pow_zero, one_mul, atUnit_X, inv_one, Units.val_one, map_one, one_mul] at ht
    exact lnd_self_divides hd ht

theorem russell_ML_mem (k : Type) [Field k] [CharZero k] :
    X₀ k ∈ ML k (Cubic.Three k) :=
  mem_ML.mpr fun _ h => russell_axis h

theorem russell_ML (k : Type) [Field k] [CharZero k] :
    ML k (Cubic.Three k) = Algebra.adjoin k ({X₀ k} : Set (Cubic.Three k)) :=
  le_antisymm (cubic_ML_le k) (Algebra.adjoin_le (Set.singleton_subset_iff.mpr (russell_ML_mem k)))

theorem russell_nonpolynomial (k : Type) [Field k] [CharZero k] :
    ¬ Nonempty (Cubic.Three k ≃ₐ[k] MvPolynomial (Fin 3) k) :=
  russell_exclusion k (russell_ML_mem k)

end

end ZariskiCancellationCharZeroDimThree.Rees

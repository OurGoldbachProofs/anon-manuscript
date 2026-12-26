import CondensedCrown.ShellAction
import CondensedCrown.ShellMoment
import CondensedCrown.ShellPrice

noncomputable section
open Finset Module Matrix CondensedZenith.Fake CondensedDeep.Grass
open scoped Classical
namespace CondensedCrown.Shell

variable {q l b : ℕ} [Fact q.Prime] {U Y : Type}
    [AddCommGroup U] [Module (ZMod q) U] [Fintype U]
    [AddCommGroup Y] [Module (ZMod q) Y] [Fintype Y]
variable [Fintype (U →ₗ[ZMod q] Y)]

variable (hq : 5 ≤ q) (hu : finrank (ZMod q) U = l)
    (hy : finrank (ZMod q) Y = b) (hs : 4*l ≤ 3*b)

open CondensedApex.Projection

abbrev size (q : ℕ) [Fact q.Prime] (U Y : Type) [AddCommGroup U] [Module (ZMod q) U]
    [AddCommGroup Y] [Module (ZMod q) Y] [Fintype (U →ₗ[ZMod q] Y)] : ℝ :=
  Fintype.card (U →ₗ[ZMod q] Y)

def signal (q : ℕ) [Fact q.Prime] (U Y : Type) [AddCommGroup U] [Module (ZMod q) U]
    [AddCommGroup Y] [Module (ZMod q) Y] [Fintype U] [Fintype (U →ₗ[ZMod q] Y)] (b l : ℕ) : ℝ :=
  weight q b l * ∑ X : U →ₗ[ZMod q] Y, full X

omit [Fintype Y] [Fintype U] in
lemma diagonal (b : ℕ) : (W (q := q) (U := U) (Y := Y) b).trace = size q U Y := by
  simp [Matrix.trace,W,table,base,size]

include hq hu hy hs

lemma square :
    ∃ t : ℝ, 0 < t ∧ t ≤ normCap l ∧ (W (q := q) (U := U) (Y := Y) b)*W b = t • W b := by
  refine ⟨_,?_,square_cap hq hu hy hs,action (by omega : 3 ≤ q) hu hy (by omega) (valAt b) ?_⟩
  · refine sum_pos' (fun _ _ => mul_self_nonneg _) ⟨0,mem_univ _,?_⟩
    simp [base]
  intro X Z h
  have hx := X.finrank_range_add_finrank_ker
  have hz := Z.finrank_range_add_finrank_ker
  rw [h] at hx
  exact congrArg (weight q b) (Nat.add_right_cancel (hx.trans hz.symm))

lemma open_action :
    (W (q := q) (U := U) (Y := Y) b) * table full = signal q U Y b l • W b := by
  rw [action (by omega : 3 ≤ q) hu hy (by omega) full]
  · unfold signal
    rw [mul_sum]
    congr 1
    refine sum_congr rfl fun X _ => ?_
    by_cases hx : Function.Injective X
    · have hh := X.finrank_range_add_finrank_ker
      rw [LinearMap.ker_eq_bot.mpr hx,finrank_bot,add_zero,hu] at hh
      rw [valAt,height,hh]
    simp [full,hx]
  intro X Z h
  simp only [full,← LinearMap.ker_eq_bot,h]

theorem signal_floor :
    gain q b l * (q:ℝ)^(l*b) / 2 ≤ |signal q U Y b l| := by
  have hc := rank_injective_count (by omega : 3 ≤ q) hu hy (by omega)
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at hc
  have ht : (q:ℝ)^(l*b)/2 ≤ (∑ X : U →ₗ[ZMod q] Y, full X) := by
    unfold full
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,div_le_iff₀ (by norm_num)]
    exact_mod_cast hc
  rw [signal,abs_mul,mul_div_assoc]
  exact mul_le_mul (bounds hq (by omega : l ≤ b)).1 (ht.trans (le_abs_self _))
    (by positivity) (abs_nonneg _)

theorem global_cap : mass (W (q := q) (U := U) (Y := Y) b) (7/4) ≤ size q U Y * normCap l := by
  unfold mass
  refine (sum_le_sum (g := fun _ => normCap l) fun A _ => ?_).trans_eq (by simp [size])
  have he := Equiv.sum_comp (Equiv.subLeft A)
    (fun B => |valAt b B| ^ ((7:ℝ)/4))
  exact he.le.trans (moment_cap hq hu hy hs)

end CondensedCrown.Shell

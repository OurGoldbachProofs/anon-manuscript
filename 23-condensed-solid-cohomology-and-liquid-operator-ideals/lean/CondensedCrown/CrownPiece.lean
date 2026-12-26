import CondensedCrown.CrownError
import CondensedCrown.JointTensor

noncomputable section
open Finset Module CondensedDeep CondensedDeep.Grass CondensedDeep.Newton
open CondensedAnalytic.OperatorIdeals CondensedAnalytic.OperatorIdeals.C3
open CondensedApex.Projection
open scoped Classical
namespace CondensedCrown.Crown

open Budget
variable {q l k : ℕ} {ι : Type} [Fintype ι]

variable [Fact q.Prime] {U X Y : Type}
  [AddCommGroup U] [Module (ZMod q) U] [Fintype U]
  [AddCommGroup X] [Module (ZMod q) X] [Fintype X]
  [AddCommGroup Y] [Module (ZMod q) Y] [Fintype Y]

variable (h : Large q) (hl : finrank (ZMod q) U = l)
    (hd : finrank (ZMod q) X = d) (hy : finrank (ZMod q) Y = b-d)
    (B : ι → U →ₗ[ZMod q] X) (C : ι → U →ₗ[ZMod q] Y)
    (P : Family q Y) (w : ℕ → ℝ)

open CondensedZenith.Direct
include h hl hd hy

lemma kernel_piece (ht : Joint.tensorConstant ≤ q) (hw : Fits P w U)
    (hk : k ≤ l) (hn : l ≤ n)
    (hr : l-k ≤ d → admissible k (remaining l k))
    (V : Spaces q U k) :
    Priced q (fun i j => piece P w k V (B i-B j) (C i-C j))
      (budget l - 2*(k:ℝ)*(l-k:ℕ) + 9) := by
  by_cases hd' : l-k ≤ d
  · let _ := hom_finite (q := q) U Y
    let _ := Fintype.ofFinite (U →ₗ[ZMod q] Y)
    have hh := tail_price h hy (id : (U →ₗ[ZMod q] Y) → _) P w hw (hk.trans hn) V (hr hd')
    unfold Priced at hh
    rw [Joint.hom_size hl hy] at hh
    have hp : 0 < q := by have := h.field; omega
    have hv := Joint.kernel_cost h.primeSize hl hd hy V.val V.property
      (pow_pos hp (sampling d (l-k))) B C (error P w V.val) hh
    rw [Nat.cast_pow] at hv
    refine hv.mono (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have hu := rate_bound h hd' params.2.1 (show (0:ℝ) ≤ 1 by norm_num)
    rw [one_mul] at hu
    have hb : 0 < (q:ℝ) := by positivity
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_right ht (by positivity)) hu
        (by unfold rate; positivity) (by positivity)) (by positivity)).trans ?_
    rw [← Real.rpow_natCast (q:ℝ) (k*d),← Real.rpow_mul hb.le,
      mul_assoc,mul_assoc,← Real.rpow_add hb,← Real.rpow_add hb]
    conv_lhs => lhs; rw [← Real.rpow_one (q:ℝ)]
    rw [← Real.rpow_add hb]
    apply Real.rpow_le_rpow_of_exponent_le h.one
    unfold remaining
    push_cast
    linarith
  have he (i j : ι) : (B i - B j).ker ≠ V.val := by
    intro he
    have ha := (B i-B j).finrank_range_add_finrank_ker
    have hb := (B i-B j).range.finrank_le
    rw [he,V.property,hl] at ha
    omega
  simp only [piece,he,↓reduceIte,zero_mul]
  exact Priced.zero _ _

end CondensedCrown.Crown

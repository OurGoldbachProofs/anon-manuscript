import AffineShiftedStrip.InternalSaving

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

namespace AffineShiftedStrip.Deletion.OddChain
open Finset
noncomputable section

variable {R : Type} [CommRing R] [Fintype R] [DecidableEq R]
  (C : OddChain R) (ψ : AddChar R ℂ)
local notation "M" => N (R:=R)

theorem simple_row (he : C.e = 1) (y : R) : #{x | x^2 = y^2} ≤ 2 := by
  have h := C.square_count y C.e le_rfl
  rw [Nat.sub_self,zero_add,show min (C.e/2) (C.v y) = 0 by omega,pow_zero,mul_one] at h
  refine le_trans (card_le_card ?_) h
  exact fun x hx => mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp hx).2,sub_self,C.zero]⟩

theorem simple_fiber (he : C.e = 1) (z : R) : #{x | x^2 = z} ≤ 2 := by
  by_cases h : ∃ y : R, y^2 = z
  · obtain ⟨y,rfl⟩ := h
    exact C.simple_row he y
  rw [filter_false_of_mem (fun x _ hx => h ⟨x,hx⟩),card_empty]
  decide

theorem simple_coeff (hψ : ψ.IsPrimitive) (he : C.e = 1) (c H r t : R) :
    energy (coeff ψ c H r t) ≤ 3*M^2 := by
  have hn := posN (R:=R)
  have h : ∑ y, C.W (y^2-c^2) ≤ 3*M := by
    refine le_trans (sum_le_sum (g:=fun y => 1 + if y^2=c^2 then M else 0) ?_) ?_
    · intro y _
      unfold W
      split
      next h =>
        rw [h,sub_self,C.zero,← C.sizeR]
        linarith
      next h =>
        have hn' : C.v (y^2-c^2) ≠ C.e := fun hv => h (sub_eq_zero.mp ((C.detects _).mp hv))
        have hb := C.bounded (y^2-c^2)
        rw [show C.v (y^2-c^2) = 0 by omega,pow_zero,add_zero]
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,
      mul_one]
    have h' : (#{y | y^2 = c^2} : ℝ) ≤ 2 := by exact_mod_cast C.simple_row he c
    change M + _ ≤ 3*M
    nlinarith only [mul_le_mul_of_nonneg_right h' hn.le]
  have hg := mul_le_mul_of_nonneg_left h hn.le
  rw [mul_sum] at hg
  refine le_trans (sum_le_sum ?_) (hg.trans_eq (by ring))
  intro y _
  rw [coeff,norm_mul,AddChar.norm_apply,mul_one]
  exact C.gauss_estimate ψ hψ _ _

theorem simple_packet (hψ : ψ.IsPrimitive) (he : C.e = 1) (c H r t : R) :
    ∑ a, ‖B ψ (coeff ψ c H r t) univ a‖^2 ≤ 12*M^3 := by
  have hn := posN (R:=R)
  let G := coeff ψ c H r t
  have d : ∑ a, ‖packet ψ G univ (-a)‖^2 ≤ 2*M*energy G := by
    refine schur ψ G _ (fun a => -a) _ (by positivity) ?_
    intro y _
    have heq (x : R) : ‖kernel ψ (fun a => -a) (x^2-y^2)‖ =
        if x^2 = y^2 then M else 0 := by
      simp only [kernel,neg_mul,← mul_neg,AddChar.sum_mulShift _ hψ,neg_eq_zero,sub_eq_zero]
      split <;> simp [N]
    simp_rw [heq]
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast C.simple_row he y) hn.le
  have d' := mul_le_mul_of_nonneg_left
    (d.trans (mul_le_mul_of_nonneg_left (C.simple_coeff ψ hψ he c H r t) (by positivity)))
    (by norm_num : (0:ℝ) ≤ 2)
  refine le_trans ?_ (d'.trans_eq (by ring))
  rw [← sum_fiberwise univ (fun a => a^2),mul_sum]
  refine sum_le_sum fun z _ => ?_
  have hg (a : R) (ha : a ∈ univ.filter (fun a => a^2 = z)) :
      ‖B ψ (coeff ψ c H r t) univ a‖^2 = ‖packet ψ G univ (-z)‖^2 := by
    rw [B,(mem_filter.mp ha).2]
  rw [sum_congr rfl hg,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast C.simple_fiber he z) (sq_nonneg _)

/-- At a simple prime the recovery is a whole power. -/
theorem simple (hψ : ψ.IsPrimitive) (he : C.e = 1) (A c H r t r' t' : R) :
    ‖raw ψ A c H r t r' t'‖ / M^5 ≤ 12 / M^2 := by
  have hn := posN (R:=R)
  have h := cs ψ A _ _ _ _ _ (C.simple_packet ψ hψ he c H r t)
    (C.simple_packet ψ hψ he c H r' t')
  rw [← sq,Real.sq_sqrt (by positivity)] at h
  refine (div_le_div_of_nonneg_right h (by positivity)).trans_eq ?_
  field_simp

theorem uniform (hψ : ψ.IsPrimitive) (A c H r t r' t' : R)
    (hv : 1 ≤ C.e) :
    ‖raw ψ A c H r t r' t'‖ / M^5 / C.Q^C.v A ≤
      16*(C.e+1:ℝ)^3*C.loss c * Real.sqrt (Real.sqrt M) / M^2 := by
  by_cases he : C.e = 1
  · have hl : 1 ≤ C.loss c := one_le_pow₀ C.Qle
    have hm : 1 ≤ M := by rw [C.sizeR]; exact one_le_pow₀ C.Qle
    have hs := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hm)
    refine le_trans (div_le_self (by positivity) (one_le_pow₀ C.Qle))
      ((C.simple ψ hψ he A c H r t r' t').trans ?_)
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg M)
    calc
      (12:ℝ) ≤ 16*(C.e+1:ℝ)^3*1*1 := by rw [he]; norm_num
      _ ≤ _ := by gcongr
  exact C.internal_quarter ψ hψ A c H r t r' t' (by omega)

end
end AffineShiftedStrip.Deletion.OddChain

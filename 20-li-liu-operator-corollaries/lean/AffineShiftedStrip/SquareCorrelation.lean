import AffineShiftedStrip.OddChain

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

namespace AffineShiftedStrip.Deletion.OddChain
open Finset
noncomputable section

variable {R : Type} [CommRing R] [Fintype R]
  (C : OddChain R) (ψ : AddChar R ℂ)
local notation "M" => N (R:=R)

def gauss (u r : R) : ℂ := ∑ x, ψ (u*x^2+r*x)
def W (u : R) : ℝ := C.Q^(C.v u)

section
variable [DecidableEq R]

/-- A quadratic phase on the whole local ring, before normalization. -/
theorem gauss_estimate (hψ : ψ.IsPrimitive) (u r : R) :
    ‖gauss ψ u r‖^2 ≤ M * C.W u := by
  let g : R → R := fun x => u*x^2+r*x
  have iden : (↑(‖gauss ψ u r‖^2) : ℂ) =
      ∑ d, ∑ x, ψ (g d) * ψ (x * (2*u*d)) := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,mul_comm,gauss,map_sum]
    simp only [sum_mul,mul_sum]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    symm
    refine Fintype.sum_equiv (Equiv.addRight x) _ _ fun d => ?_
    simp only [Equiv.coe_addRight,← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul,g]
    congr 1
    ring
  have card : #{d | 2*u*d = 0} = C.q ^ C.v u := by
    have he : ∀ d, 2*u*d = 0 ↔ C.e - C.v u ≤ C.v d := by
      intro d
      rw [← C.detects,C.mul,C.mul,C.two]
      omega
    simp only [he,C.count _ (Nat.sub_le _ _),Nat.sub_sub_self (C.bounded u)]
  have h := norm_sum_le univ (fun d => ∑ x, ψ (g d) * ψ (x * (2*u*d)))
  rw [← iden,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at h
  refine h.trans_eq ?_
  have normeq (d : R) : ‖∑ x, ψ (g d) * ψ (x * (2*u*d))‖ =
      if 2*u*d = 0 then M else 0 := by
    rw [← mul_sum,AddChar.sum_mulShift _ hψ,norm_mul,AddChar.norm_apply,one_mul]
    split <;> simp [N]
  simp_rw [normeq]
  rw [← sum_filter,sum_const,card,nsmul_eq_mul,Nat.cast_pow,mul_comm]
  rfl



/-- Sum an arbitrary nonnegative function of the valuation over a square row. -/
theorem weight (y : R) (F : ℕ → ℝ) (H : ℝ) (hF : ∀ j, 0 ≤ F j)
    (hk : ∀ j ≤ C.e, C.Q^(C.e-j+min (j/2) (C.v y))*F j ≤ H) :
    ∑ x : R, F (C.v (x^2-y^2)) ≤ 2*(C.e+1:ℝ)*H := by
  rw [← sum_fiberwise_of_maps_to (g:=fun x => C.v (x^2-y^2))
    (t:=range (C.e+1)) (fun _ _ => mem_range.mpr (Nat.lt_succ_of_le (C.bounded _)))]
  refine (sum_le_card_nsmul _ _ (2*H) ?_).trans_eq (by rw [nsmul_eq_mul,card_range]; push_cast; ring)
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  have hs : #{x | C.v (x^2-y^2) = j} ≤ 2*C.q^(C.e-j+min (j/2) (C.v y)) := by
    refine le_trans (card_le_card ?_) (C.square_count y j hj')
    exact fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.ge⟩
  rw [sum_congr rfl (g:=fun _ => F j) (fun _ h => congrArg F (mem_filter.mp h).2),
    sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (hF j)).trans ?_
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hk _ hj') (by norm_num)

theorem weighted (c : R) :
    ∑ x, C.W (x^2-c^2) ≤ 2*(C.e+1:ℝ)*(M*C.loss c) := by
  have hq := lt_of_lt_of_le zero_lt_one C.Qle
  refine C.weight c (fun j => C.Q^j) _ (fun _ => by positivity) ?_
  intro j hj
  rw [C.sizeR,loss,← pow_add,← pow_add]
  exact pow_le_pow_right₀ C.Qle (by omega)

theorem weightedRoot (c : R) :
    ∑ x, Real.sqrt (M * C.W (x^2-c^2)) ≤ 2*(C.e+1:ℝ)*(M*Real.sqrt M) := by
  refine C.weight c (fun j => Real.sqrt (M*C.Q^j)) _ (fun _ => by positivity) ?_
  intro j hj
  have hq := lt_of_lt_of_le zero_lt_one C.Qle
  have hn : 0 < M := by unfold N; positivity
  rw [← Real.sqrt_sq (by positivity : 0 ≤ C.Q^(C.e-j+min (j/2) (C.v c))),
    ← Real.sqrt_mul (sq_nonneg _),Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt hn.le,C.sizeR,← pow_mul,← pow_add,← pow_add,← pow_mul,← pow_add]
  exact pow_le_pow_right₀ C.Qle (by omega)

end
def coeff (c H r t y : R) := gauss ψ (y^2-c^2) (r-2*H*y) * ψ (t*y)
def energy (G : R → ℂ) := ∑ y, ‖G y‖^2

theorem coeff_energy [DecidableEq R] (hψ : ψ.IsPrimitive) (c H r t : R) :
    energy (coeff ψ c H r t) ≤ 2*(C.e+1:ℝ)*M^2*C.loss c := by
  have h := mul_le_mul_of_nonneg_left (C.weighted c) (by unfold N; positivity : 0 ≤ M)
  rw [mul_sum] at h
  refine le_trans (sum_le_sum ?_) (h.trans_eq (by ring))
  intro y _
  rw [coeff,norm_mul,AddChar.norm_apply,mul_one]
  exact C.gauss_estimate ψ hψ _ _

def packet (G : R → ℂ) (s : Finset R) (a : R) := ∑ y ∈ s, G y * ψ (a*y^2)
def kernel (F : R → R) (u : R) := ∑ a, ψ (F a*u)

theorem schur (G : R → ℂ) (s : Finset R) (F : R → R) (D : ℝ) (hd : 0 ≤ D)
    (rows : ∀ y ∈ s, ∑ x ∈ s, ‖kernel ψ F (x^2-y^2)‖ ≤ D) :
    ∑ a, ‖packet ψ G s (F a)‖^2 ≤ D * energy G := by
  have expand : (↑(∑ a, ‖packet ψ G s (F a)‖^2) : ℂ) =
      ∑ x ∈ s, ∑ y ∈ s, G x * starRingEnd ℂ (G y) * kernel ψ F (x^2-y^2) := by
    simp only [Complex.ofReal_sum,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,packet,
      map_sum,map_mul,kernel,sum_mul,mul_sum]
    conv_rhs => rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun a _ => ?_
    rw [← AddChar.map_neg_eq_conj,mul_sub,sub_eq_add_neg,AddChar.map_add_eq_mul]
    ring
  let K := fun x y => ‖kernel ψ F (x^2-y^2)‖
  have sym (x y : R) : K x y = K y x := by
    have h : kernel ψ F (x^2-y^2) = starRingEnd ℂ (kernel ψ F (y^2-x^2)) := by
      simp only [kernel,map_sum,← AddChar.map_neg_eq_conj,← mul_neg,neg_sub]
    simp [K,h]
  have term : (∑ x ∈ s, ∑ y ∈ s, ‖G y‖^2*K x y) ≤ D*energy G := by
    rw [sum_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ s)
      (fun i _ _ => sq_nonneg ‖G i‖)) hd)
    rw [mul_sum]
    refine sum_le_sum fun y hy => ?_
    rw [← mul_sum,mul_comm]
    exact mul_le_mul_of_nonneg_right (rows _ hy) (sq_nonneg _)
  have flip : (∑ x ∈ s, ∑ y ∈ s, ‖G x‖^2*K x y) ≤ D*energy G := by
    rw [sum_comm]
    refine le_trans (le_of_eq ?_) term
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [sym]
  have b := norm_sum_le s (fun x => ∑ y ∈ s, G x * starRingEnd ℂ (G y) * kernel ψ F (x^2-y^2))
  rw [← expand,Complex.norm_real,Real.norm_of_nonneg (sum_nonneg (fun _ _ => sq_nonneg _))] at b
  refine b.trans (le_trans ?_ (show (∑ x ∈ s, ∑ y ∈ s, ‖G x‖^2*K x y)/2 +
    (∑ x ∈ s, ∑ y ∈ s, ‖G y‖^2*K x y)/2 ≤ D*energy G by linarith))
  simp only [sum_div,← sum_add_distrib]
  refine sum_le_sum fun x _ => (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
  rw [norm_mul,norm_mul,RCLike.norm_conj]
  change ‖G x‖*‖G y‖*K x y ≤ _
  nlinarith only [mul_nonneg (sq_nonneg (‖G x‖-‖G y‖)) (show 0 ≤ K x y from norm_nonneg _)]

end
end AffineShiftedStrip.Deletion.OddChain

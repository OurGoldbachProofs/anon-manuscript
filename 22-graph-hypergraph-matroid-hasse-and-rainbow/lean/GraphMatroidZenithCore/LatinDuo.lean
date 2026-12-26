import GraphMatroidZenithCore.LatinSwitched

/-! An exact two-board generating series. The residual board is the complement
of the union, with no choice of order or decomposition on that complement. -/

noncomputable section
namespace GraphMatroidZenith
open Finset MvPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {p q : ℕ}

abbrev LatinDuo (ι : Type*) [Fintype ι] [DecidableEq ι] := ι × ι × ↥(latinAll ι)

def latinDuoBoard (x : LatinDuo ι) : LatinBoard ι := x.2.2.val.1 + x.2.2.val.2.1

open scoped Classical in
def latinDuoWeight (p q : ℕ) (a : ι) (x : LatinDuo ι) :=
  if LatinRegular q x.2.2.val.2.2 then
    (p : ℤ)^2 * latinSwitched p a x.1 x.2.1 x.2.2.val
  else 0

theorem latinComplement_reg (hc : Fintype.card ι = 2*p+q)
    {x : LatinTriple ι} (hx : x ∈ latinAll ι)
    (h : latinDetWeight p x.1 * latinDetWeight p x.2.1 ≠ 0) :
    LatinRegular q x.2.2 := by
  have hr := (latinDet_live (left_ne_zero_of_mul h)).1
  have ht := (latinDet_live (right_ne_zero_of_mul h)).1
  have hs := latinTriple_small ((latinAll_mem _).mp hx)
  constructor
  · intro e; specialize hs e; omega
  · intro i
    have hh := sum_congr (s₁ := univ) rfl (fun j _ => hs (i,j))
    simp only [sum_add_distrib,hr.row,ht.row,sum_const,card_univ,smul_eq_mul,mul_one,hc] at hh
    omega
  · intro j
    have hh := sum_congr (s₁ := univ) rfl (fun i _ => hs (i,j))
    simp only [sum_add_distrib,hr.col,ht.col,sum_const,card_univ,smul_eq_mul,mul_one,hc] at hh
    omega

theorem latinDuoBoard_eq (y : LatinDuo ι) {D : LatinBoard ι} (hd : D ≤ latinJ ι) :
    latinDuoBoard y = D ↔ y.2.2.val.2.2 = latinJ ι - D := by
  have h : latinDuoBoard y + y.2.2.val.2.2 = latinJ ι := by
    rw [latinDuoBoard,add_assoc]
    exact (latinAll_mem _).mp y.2.2.property
  constructor
  · intro he
    rw [he] at h
    rw [← h,add_tsub_cancel_left]
  · intro he
    rw [he] at h
    exact add_right_cancel (h.trans (add_tsub_cancel_of_le hd).symm)

theorem latinDuo_series (hp : 2 ≤ p) (hc : Fintype.card ι = 2*p+q) (a : ι) :
    LatinAgrees (latinDPoly p ι ^ 2) (latinSeries latinDuoBoard (latinDuoWeight p q a)) := by
  classical
  intro D hd
  let W (A : LatinBoard ι) : ℤ :=
    if A = latinJ ι - D ∧ LatinRegular q A then 1 else 0
  have hw : ∀ x ∈ latinAll ι, W x.2.2 ≠ 0 → LatinRegular q x.2.2 := by
    intro x _ h
    by_contra he
    simp [W,he] at h
  have he : ((latinDPoly p ι)^2).coeff D =
      ∑ x ∈ latinAll ι, latinDetWeight p x.1 * latinDetWeight p x.2.1 * W x.2.2 := by
    rw [latinTwo_coeff p hd]
    apply sum_congr rfl
    intro x hx
    by_cases h : latinDetWeight p x.1 * latinDetWeight p x.2.1 = 0
    · simp [h]
    simp [W,latinComplement_reg hc hx h]
  rw [he,latinSwitch hp hc a W hw,latinSeries,coeff_sum,Fintype.sum_prod_type,Finset.mul_sum]
  apply sum_congr rfl
  intro u _
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  apply sum_congr rfl
  intro v _
  rw [Finset.mul_sum,← sum_attach (latinAll ι)]
  apply sum_congr rfl
  intro x _
  rw [coeff_monomial]
  have hr := latinDuoBoard_eq (u,v,x) hd
  simp only [W,hr,latinDuoWeight]
  split_ifs <;> simp_all only [not_true_eq_false,one_mul,zero_mul,mul_zero,
    true_and,false_and]

end GraphMatroidZenith

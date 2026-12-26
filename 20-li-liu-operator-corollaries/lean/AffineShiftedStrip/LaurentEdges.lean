import AffineShiftedStrip.Hankel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000

namespace AffineShiftedStrip.Kloosterman.Hankel
open Finset
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {y : ℕ}

/-- Coefficient i represents the digit of T^(-i-1). -/
def digits (s : Fin y → K) (i : ℕ) := if h : i < y then s ⟨i,h⟩ else 0

abbrev Code (K : Type) (L : ℕ) := (Fin L → K) × (Fin (L+1) → K) × (Fin L → K)

def decode (y L : ℕ) (w : Code K L) (i : Fin y) : K :=
  if i.val < y-L then
    PowerSeries.coeff i.val ((PowerSeries.mk (digits w.2.1))⁻¹ * PowerSeries.mk (digits w.1))
  else digits w.2.2 (i.val-(y-L))

variable [Fintype K]
def major (K : Type) [Field K] [Fintype K] (y L : ℕ) :=
  (univ.filter (fun w : Code K L => digits w.2.1 0 ≠ 0)).image (decode y L)

theorem major_card (y L : ℕ) : (major K y L).card ≤ Fintype.card K ^ (3*L+1) := by
  refine card_image_le.trans ((card_filter_le _ _).trans ?_)
  simp only [card_univ,Code,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,← pow_add]
  exact le_of_eq (congrArg (Fintype.card K ^ ·) (by omega))

omit [Fintype K] in
theorem series_code (P : Polynomial K) (n : ℕ) (hp : ∀ i ≥ n, P.coeff i = 0) :
    PowerSeries.mk (digits (fun i : Fin n => P.coeff i.val)) = (P : PowerSeries K) := by
  ext i
  rw [PowerSeries.coeff_mk,Polynomial.coeff_coe]
  unfold digits
  split
  · rfl
  next h => exact (hp _ (by omega)).symm

omit [Fintype K] in
theorem division (P Q : Polynomial K) (s : ℕ → K) (L : ℕ)
    (hq : Q.coeff 0 ≠ 0)
    (h : ∀ k < L, PowerSeries.coeff k ((Q : PowerSeries K) * PowerSeries.mk s) = P.coeff k)
    (i : ℕ) (hi : i < L) :
    PowerSeries.coeff i ((Q : PowerSeries K)⁻¹ * (P : PowerSeries K)) = s i := by
  have hc : PowerSeries.constantCoeff (Q : PowerSeries K) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,Polynomial.coeff_coe]
    exact hq
  calc
    _ = PowerSeries.coeff i ((Q : PowerSeries K)⁻¹ *
        ((Q : PowerSeries K) * PowerSeries.mk s)) := by
      rw [PowerSeries.coeff_mul,PowerSeries.coeff_mul]
      apply sum_congr rfl
      intro p hp
      have e : p.1+p.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [h _ (by omega),Polynomial.coeff_coe]
    _ = _ := by rw [← mul_assoc,PowerSeries.inv_mul_cancel _ hc,one_mul,PowerSeries.coeff_mk]

theorem low_rank (m n L : ℕ) (hy : y = m+n-1) (hm : L < m) (hn : L < n)
    (s : Fin y → K) (hr : (H (digits s) m n).rank ≤ L) : s ∈ major K y L := by
  obtain ⟨j,hj,P,Q,hq,hQ,hP,hs⟩ := rationalPrefix (digits s) m n L hm hn hr
  let w : Code K L := ⟨fun i => P.coeff i,fun i => Q.coeff i,fun i => digits s (y-L+i)⟩
  refine mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · simpa [w,digits] using hq
  funext i
  unfold decode
  split
  next h =>
    dsimp only [w]
    rw [series_code Q (L+1) (fun k hk => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)),
        series_code P L (fun k hk => hP k (by omega)),
        division P Q (digits s) _ hq hs _ (by omega)]
    simp [digits]
  next h =>
    have ht : i.val-(y-L) < L := by omega
    simp [digits,w,ht, Nat.add_sub_of_le (le_of_not_gt h)]

theorem minor_rank (m n L : ℕ) (hy : y = m+n-1) (hm : L < m) (hn : L < n)
    (s : Fin y → K) (hs : s ∉ major K y L) :
    L+1 ≤ (H (digits s) m n).rank :=
  Nat.lt_of_not_le fun h => hs (low_rank m n L hy hm hn s h)

/-- Both endpoints must pass every prescribed polynomial test. -/
def good {α : Type} (tests : α → Finset (Polynomial K)) (ρ : α → ℕ → K)
    (cut : α → Polynomial K → ℕ) (v : α) : Prop :=
  ∀ P ∈ tests v, ∃ i < cut v P, (∑ j ∈ range (P.natDegree+1), P.coeff j * ρ v (i+j)) ≠ 0

omit [Fintype K] in
theorem edge_partition {α : Type} (tests : α → Finset (Polynomial K)) (ρ : α → ℕ → K)
    (cut : α → Polynomial K → ℕ) (E : Finset (α × α)) (w : α × α → ℂ) :
    let g := good tests ρ cut
    let ok := fun e : α × α => g e.1 ∧ g e.2
    (∑ e ∈ E, w e) = (∑ e ∈ E with ok e, w e) + ∑ e ∈ E with ¬ok e, w e ∧
    ‖∑ e ∈ E with ¬ok e, w e‖ ≤
      (∑ e ∈ E with ¬g e.1, ‖w e‖) + ∑ e ∈ E with ¬g e.2, ‖w e‖ := by
  intro g ok
  refine ⟨(sum_filter_add_sum_filter_not E ok w).symm, (norm_sum_le _ _).trans ?_⟩
  rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  by_cases a : g e.1 <;> by_cases b : g e.2 <;> simp [ok,a,b,norm_nonneg]

end
end AffineShiftedStrip.Kloosterman.Hankel

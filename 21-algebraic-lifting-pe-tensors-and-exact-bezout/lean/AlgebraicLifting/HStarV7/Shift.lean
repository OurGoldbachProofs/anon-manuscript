import AlgebraicLifting.HStar.Dilation
import AlgebraicLifting.HStar.Reflexive

/-! The full open numerator, including its zero tail. Reflection at an
arbitrary degree is equivalent to a shift of the two Ehrhart series. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStarV7

open Ehrhart HStar MixedVolume Finset Polynomial
open scoped Pointwise


variable {ι : Type} [Fintype ι] {P : Set (ι → ℝ)} {s c : ℕ}

theorem open_tail (hp : IntegralHull P) (hi : (interior P).Nonempty)
    {i : ℕ} (hi' : dim P + 1 < i) :
    PowerSeries.coeff i (openSeries (interior P) * (1 - PowerSeries.X) ^ (dim P + 1)) = 0 := by
  obtain ⟨V,hV,rfl⟩ := hp
  rw [Set.image_eq_range] at hi hi' ⊢
  let _ := hV.fintype
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let v := fun z : V => z.val
  let w := embedZ ∘ v
  have hd := full_dim (convex_convexHull _ _) hi
  obtain ⟨q,hq,hg⟩ := exists_transverse (liftMap w) (cone_room w hi)
  rw [interior_inter] at hq
  have h : 0 < q.1 := interior_subset hq.2
  rw [hd] at hi' ⊢
  change PowerSeries.coeff i (openSeries (interior (convexHull ℝ (Set.range (embedZ ∘ v)))) *
    (1 - PowerSeries.X) ^ (Fintype.card ι + 1)) = 0
  rw [interior_series (v := v) hq.1 hg h,Polynomial.coeff_coe,tiles,finsetSum_coeff]
  apply sum_eq_zero
  intro a _
  rw [map_neg,Frame.numerator,finsetSum_coeff]
  apply sum_eq_zero
  intro y _
  have he := (frameOf a).box_nonneg ((frameOf a).opposite (-(coords a q)) y)
  rw [Frame.opposite_height] at he
  rw [coeff_X_pow,ite_eq_right (by omega)]

/-- Symmetry includes the support condition above the specified degree. -/
def Palindrome (p : ℝ[X]) (s : ℕ) : Prop :=
  p.natDegree ≤ s ∧ ∀ i ≤ s, p.coeff i = p.coeff (s-i)

theorem palindrome_iff_series (hp : IntegralHull P) (hi : (interior P).Nonempty)
    (hd : s + c = dim P + 1) :
    Palindrome (hStar P) s ↔ openSeries (interior P) = PowerSeries.X ^ c * series P := by
  have he := (ambient hp hi).1
  constructor
  · rintro ⟨hdg,h⟩
    let u := PowerSeries.invOneSubPow ℝ (dim P + 1)
    apply mul_right_cancel₀ (show (1 - PowerSeries.X : PowerSeries ℝ) ^ (dim P + 1) ≠ 0 by
      rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow]
      exact (u⁻¹).ne_zero)
    rw [mul_assoc,he.closed]
    ext i
    rw [PowerSeries.coeff_X_pow_mul',Polynomial.coeff_coe]
    rcases le_or_gt i (dim P + 1) with his|his
    · rw [he.reflection i his]
      split
      · rw [h (i-c) (by omega),show s - (i-c) = dim P + 1 - i by omega]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
    rw [open_tail hp hi his,coeff_eq_zero_of_natDegree_lt (by omega)]
    simp
  intro h
  have hh (i : ℕ) (hi' : i ≤ dim P + 1) := he.reflection i hi'
  simp only [h,mul_assoc,he.closed,PowerSeries.coeff_X_pow_mul',Polynomial.coeff_coe] at hh
  constructor
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi'
    rcases le_or_gt i (dim P + 1) with hi₀|hi₀
    · have hi₁ := hh (dim P + 1 - i) (by omega)
      rw [ite_eq_right (by omega),Nat.sub_sub_self hi₀] at hi₁
      exact hi₁.symm
    exact coeff_eq_zero_of_natDegree_lt ((HStar.degree P).trans_lt (by omega))
  intro i hi'
  have hi₀ := hh (i+c) (by omega)
  rw [ite_eq_left (by omega),Nat.add_sub_cancel,← hd,Nat.add_sub_add_right] at hi₀
  exact hi₀

omit [Fintype ι] in
theorem shifted_counts (hc : 0 < c) :
    openSeries (interior P) = PowerSeries.X ^ c * series P ↔
    (∀ t : ℕ, 0 < t → t < c → count (interior P) t = 0) ∧
    (∀ t : ℕ, count (interior P) (t+c) = count P t) := by
  constructor
  · intro h
    constructor
    · intro t ht ht'
      have he := congrArg (PowerSeries.coeff t) h
      simpa [openSeries,ht.ne',PowerSeries.coeff_X_pow_mul',not_le.mpr ht'] using he
    intro t
    have he := congrArg (PowerSeries.coeff (t+c)) h
    rw [PowerSeries.coeff_X_pow_mul,series,openSeries,PowerSeries.coeff_mk,
      PowerSeries.coeff_mk,ite_eq_right (by omega)] at he
    exact_mod_cast he
  rintro ⟨hz,he⟩
  ext t
  rw [openSeries,PowerSeries.coeff_mk,PowerSeries.coeff_X_pow_mul',series,PowerSeries.coeff_mk]
  rcases le_or_gt c t with ht|ht
  · rw [ite_eq_right (by omega),ite_eq_left ht,← he,Nat.sub_add_cancel ht]
  rw [ite_eq_right (not_le.mpr ht)]
  split
  · rfl
  rw [hz t (by omega) ht,Nat.cast_zero]

theorem shift_stride (hp : IntegralHull P) (hi : (interior P).Nonempty)
    (hc : 0 < c) (hs : ∀ t : ℕ, count (interior P) (t*c+c) = count P (t*c)) :
    ∀ t : ℕ, count (interior P) (t+c) = count P t := by
  obtain ⟨p,_,_,_,h,h'⟩ := hp.ehrhart hi
  let f := p.comp (-(X + C (c : ℝ)))
  let g := C ((-1 : ℝ)^Fintype.card ι) * p
  have eq (t : ℕ) : f.eval (t : ℝ) = g.eval (t : ℝ) ↔
      count (interior P) (t+c) = count P t := by
    rw [show f = _ from rfl,show g = _ from rfl,eval_comp,eval_neg,eval_add,eval_X,
      eval_C,← Nat.cast_add,h' _ (by omega),eval_mul,eval_C,h,mul_right_inj'
      (pow_ne_zero _ (by norm_num : (-1:ℝ) ≠ 0)),Nat.cast_inj]
  have hfg : f = g := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hinj : Function.Injective (fun t : ℕ => (↑(t*c : ℕ) : ℝ)) := by
      intro x y hxy
      exact Nat.eq_of_mul_eq_mul_right hc (Nat.cast_injective (R := ℝ) hxy)
    apply (Set.infinite_range_of_injective hinj).mono
    rintro _ ⟨t,rfl⟩
    exact (eq _).mpr (hs t)
  exact fun t => (eq t).mp (by rw [hfg])

end AlgebraicLifting.HStarV7

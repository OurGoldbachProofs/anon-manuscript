import AffineShiftedStrip.ThreeStep.Weyl

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000

namespace AffineShiftedStrip.ThreeStep.Weyl
open Finset
open scoped ComplexConjugate
noncomputable section
variable {N m k : ℕ} [NeZero N]

omit [NeZero N] in
theorem base_inj (hm : m ≤ N) : Function.Injective (base N m) := by
  intro i j h
  have t := congrArg ZMod.val h
  simp only [base,ZMod.val_natCast,Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt hm),
    Nat.mod_eq_of_lt (lt_of_lt_of_le j.isLt hm)] at t
  exact Fin.ext t

def moves (N m k : ℕ) : Finset (Fin m) :=
  univ.filter (fun i => m ≤ i.val+k ∧ i.val+k < N)

omit [NeZero N] in
theorem count (hm : m ≤ N) (hk : k < N) :
    (moves N m k).card = min (min k (N-k)) (min m (N-m)) := by
  have eq : (moves N m k).image Fin.val = Ico (m-k) (min m (N-k)) := by
    ext j
    rw [mem_image,mem_Ico]
    constructor
    · rintro ⟨i,hi,rfl⟩
      have := (mem_filter.mp hi).2
      omega
    · intro h
      exact ⟨⟨j,by omega⟩,mem_filter.mpr ⟨mem_univ _,by dsimp; omega⟩,rfl⟩
  rw [← card_image_of_injective _ Fin.val_injective,eq,Nat.card_Ico]
  omega

omit [NeZero N] in
theorem moved_out (hm : m ≤ N) {i : Fin m} (hi : i ∈ moves N m k) (j : Fin m) :
    raised N k i i ≠ base N m j := by
  obtain ⟨h1,h2⟩ := (mem_filter.mp hi).2
  intro h
  have e := congrArg ZMod.val h
  simp only [raised,base,ite_true,← Nat.cast_add,ZMod.val_natCast,Nat.mod_eq_of_lt h2,
    Nat.mod_eq_of_lt (lt_of_lt_of_le j.isLt hm)] at e
  omega

omit [NeZero N] in
theorem raised_inj (hm : m ≤ N) {i : Fin m} (hi : i ∈ moves N m k) :
    Function.Injective (raised N k i) := by
  intro j l h
  have off (v : Fin m) (hv : i ≠ v) : raised N k i v = base N m v := by simp [raised,hv]
  by_cases hj : i = j
  · subst j
    by_contra hl
    exact moved_out hm hi _ (h.trans (off _ hl))
  by_cases hl : i = l
  · subst l
    exact False.elim (moved_out hm hi _ (h.symm.trans (off _ hj)))
  exact base_inj hm ((off _ hj).symm.trans (h.trans (off _ hl)))

theorem invalid (hm : m ≤ N) (hk : 0 < k) (ht : k < N) (i : Fin m)
    (hi : i ∉ moves N m k) (x : Sample N m) : det (raised N k i) x = 0 := by
  simp only [moves,mem_filter,mem_univ,true_and] at hi
  have hj : (i.val+k)%N < m ∧ (i.val+k)%N ≠ i.val := by
    by_cases h : i.val+k < N
    · rw [Nat.mod_eq_of_lt h]; omega
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]; omega
  let j : Fin m := ⟨_,hj.1⟩
  have hne : i ≠ j := fun e => hj.2 (congrArg Fin.val e.symm)
  have same : raised N k i i = raised N k i j := by
    simp [raised,base,hne,j, ZMod.natCast_mod]
  apply Matrix.det_zero_of_row_eq hne
  funext l
  simp [same]

theorem weighted (hm : m ≤ N) (hk : 0 < k) (ht : k < N) :
    (∑ x : Sample N m, (powerSum k x * det (base N m) x) *
      conj (powerSum k x * det (base N m) x)) =
      ((moves N m k).card:ℂ) * total N m := by
  let s := moves N m k
  have eq (x : Sample N m) : powerSum k x * det (base N m) x =
      ∑ i ∈ s, det (raised N k i) x := by
    rw [multiply]
    exact (sum_subset (subset_univ s) (fun i _ h => invalid hm hk ht i h x)).symm
  simp only [eq,map_sum,sum_mul_sum]
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm,sum_eq_single i]
  · rw [overlap _ _ (raised_inj hm hi) (.inl rfl),ite_eq_left rfl]
  · intro j hj hji
    have sep (l : Fin m) : raised N k i j ≠ raised N k j l := by
      have e : raised N k i j = base N m j := by simp [raised,Ne.symm hji]
      rw [e]
      by_cases hl : j = l
      · subst l
        exact Ne.symm (moved_out hm hj _)
      · simp only [raised,ite_eq_right hl,add_zero]
        exact fun a => hl (base_inj hm a)
    rw [overlap _ _ (raised_inj hm hi) (.inr ⟨j,sep⟩),
        ite_eq_right (fun h => sep j (congrFun h j))]
  · exact fun h => False.elim (h hi)

def mean (N m : ℕ) [NeZero N] (f : Sample N m → ℂ) :=
  (∑ x, f x * (det (base N m) x * conj (det (base N m) x))) / total N m

theorem total_ne : total N m ≠ 0 := by
  unfold total
  exact mul_ne_zero (by exact_mod_cast (Nat.factorial_pos m).ne')
    (pow_ne_zero _ (by exact_mod_cast NeZero.ne N))

theorem probability (hm : m ≤ N) : mean N m (fun _ => 1) = 1 := by
  unfold mean
  simp only [one_mul]
  rw [overlap _ _ (base_inj hm) (.inl rfl),ite_eq_left rfl, div_self total_ne]

theorem second (hm : m ≤ N) (hk : 0 < k) (ht : k < N) :
    mean N m (fun x => (‖powerSum k x‖:ℂ)^2) =
      (min (min k (N-k)) (min m (N-m)) : ℕ) := by
  unfold mean
  rw [← count hm ht,div_eq_iff total_ne,← weighted hm hk ht]
  apply sum_congr rfl
  intro x _
  dsimp only
  rw [map_mul,← Complex.ofReal_pow,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  ring

theorem fourth (hm : m ≤ N) :
    mean N m (fun x => (‖powerSum N x‖:ℂ)^4) = (m:ℂ)^4 := by
  have h (x : Sample N m) : powerSum N x = m := by
    simp [powerSum,← AddChar.map_nsmul_eq_pow,nsmul_eq_mul]
  unfold mean
  simp only [h, Complex.norm_natCast,Complex.ofReal_natCast,← mul_sum]
  rw [overlap _ _ (base_inj hm) (.inl rfl),ite_eq_left rfl, mul_div_cancel_right₀ _ total_ne]

end
end AffineShiftedStrip.ThreeStep.Weyl

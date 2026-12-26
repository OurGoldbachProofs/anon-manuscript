import AlgebraicLifting.Convex.Polarization

/-! Additivity, positive homogeneity and permutation invariance of the
unnormalized polarization on arbitrary compact convex bodies. -/
set_option Elab.async false
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace AlgebraicLifting.Convex
open MeasureTheory Filter Topology Finset MixedVolume
open scoped Pointwise
variable {ι : Type} [Fintype ι]

open Function
variable [DecidableEq ι] {P Q : Set (ι → ℝ)} {A : ι → Set (ι → ℝ)}

omit [Fintype ι] in
theorem update_body (h : ∀ j, Body (A j)) (i : ι) (p : Body P) :
    ∀ j, Body (update A i P j) := by
  intro j
  by_cases e : j = i
  · subst j; rw [update_self]; exact p
  rw [update_of_ne e]; exact h j

theorem mixed_zero (A : ι → Set (ι → ℝ)) (i : ι) : mixedVolume (update A i 0) = 0 := by
  unfold mixedVolume
  rw [← insert_erase (mem_univ i),sum_powerset_insert (notMem_erase i univ),← sum_add_distrib]
  apply sum_eq_zero
  intro s hs
  have he := mem_powerset.mp hs
  have hi : i ∉ s := fun h => notMem_erase _ _ (he h)
  have hc := card_le_card he
  rw [card_erase_of_mem (mem_univ i),card_univ] at hc
  have hp := Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨i⟩)
  rw [card_insert_of_notMem hi,sum_insert hi,update_self,zero_add,
    show Fintype.card ι - s.card = Fintype.card ι - (s.card + 1) + 1 by omega,pow_succ]
  ring

theorem mixed_add (h : ∀ j, Body (A j)) (i : ι) (p : Body P) (q : Body Q) :
    mixedVolume (update A i (P+Q)) = mixedVolume (update A i P) + mixedVolume (update A i Q) := by
  have hz := (offset_eq _ (update_body h i Body.zero) p).trans (mixed_zero A i)
  rw [← offset_eq _ (update_body h i q) p,← sub_zero (offset P _),← hz,
    mixedVolume,mixedVolume,offset,offset,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  have he (S : Set (ι → ℝ)) (t : Finset ι) (hi : i ∉ t) :
      ∑ j ∈ t, update A i S j = ∑ j ∈ t, A j := by
    apply sum_congr rfl
    exact fun j hj => update_of_ne (fun e : j = i => hi (e ▸ hj)) _ _
  by_cases hi : i ∈ s
  · have hs (S : Set (ι → ℝ)) : ∑ j ∈ s, update A i S j = S + ∑ j ∈ s.erase i, A j := by
      rw [← add_sum_erase _ _ hi,update_self,he _ _ (notMem_erase _ _)]
    rw [hs,hs,hs,hs,zero_add,add_assoc]
    ring
  rw [he _ _ hi,he _ _ hi,he _ _ hi,he _ _ hi]
  ring

theorem positive_linear (f : ℝ → ℝ) (hp : ∀ x, 0 ≤ x → 0 ≤ f x)
    (ha : ∀ x y, 0 ≤ x → 0 ≤ y → f (x+y) = f x + f y)
    (t : ℝ) (ht : 0 ≤ t) : f t = t * f 1 := by
  have mono (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : f x ≤ f y := by
    have h := ha x (y-x) hx (sub_nonneg.mpr hxy)
    rw [add_sub_cancel] at h
    linarith only [h,hp (y-x) (sub_nonneg.mpr hxy)]
  have nat (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : f (x*n) = n * f x := by
    induction n with
    | zero =>
      have h := ha 0 0 le_rfl le_rfl
      rw [zero_add] at h
      simp only [Nat.cast_zero,mul_zero,zero_mul]
      linarith
    | succ n ih =>
      rw [Nat.cast_succ,mul_add,mul_one,ha _ _ (by positivity) hx,ih,add_mul,one_mul]
  have atNat (n : ℕ) : f n = n * f 1 := by simpa using nat 1 zero_le_one n
  by_contra hn
  obtain ⟨n,hn'⟩ := exists_nat_gt (f 1 / |f t - t * f 1|)
  have hb := (div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hn))).mp hn'
  let k := ⌊t * n⌋₊
  have h₁ := mono k (t*n) (Nat.cast_nonneg _) (Nat.floor_le (by positivity))
  have h₂ := mono (t*n) (↑(k+1 : ℕ)) (by positivity)
    (by rw [Nat.cast_succ]; exact (Nat.lt_floor_add_one _).le)
  rw [atNat,nat t ht] at h₁
  rw [atNat,nat t ht,Nat.cast_succ] at h₂
  have l := mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ t*n from Nat.floor_le (by positivity))
    (hp 1 zero_le_one)
  have u := mul_le_mul_of_nonneg_right (show t*n ≤ (k:ℝ)+1 from (Nat.lt_floor_add_one _).le)
    (hp 1 zero_le_one)
  rw [← abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),← abs_mul] at hb
  exact (not_le.mpr hb) (abs_le.mpr ⟨by linarith only [h₁,u],by linarith only [h₂,l]⟩)

theorem mixed_smul (h : ∀ j, Body (A j)) (i : ι) (p : Body P) {t : ℝ} (ht : 0 ≤ t) :
    mixedVolume (update A i (t • P)) = t * mixedVolume (update A i P) := by
  let f := fun r : ℝ => mixedVolume (update A i (r • P))
  have ha (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : f (x+y) = f x + f y := by
    unfold f
    rw [p.convex.add_smul hx hy,mixed_add h i (p.smul _) (p.smul _)]
  simpa only [f,one_smul] using positive_linear f
    (fun x _ => mixed_nonneg _ (update_body h i (p.smul x))) ha t ht

omit [DecidableEq ι] in
theorem mixed_perm (A : ι → Set (ι → ℝ)) (e : Equiv.Perm ι) :
    mixedVolume (fun i => A (e i)) = mixedVolume A := by
  classical
  unfold mixedVolume
  have he : univ.image e = univ := by ext i; simp
  conv => rhs; rw [← he,powerset_image,
    sum_image (image_injective e.injective).injOn]
  exact sum_congr rfl (fun s _ => by
    rw [card_image_of_injective _ e.injective,sum_image e.injective.injOn])

end AlgebraicLifting.Convex

import AffineShiftedStrip.CoprimeCount

namespace AffineShiftedStrip.Singular
open Finset Polynomial PowerSeries
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

variable {ι K : Type*} [Fintype ι] [Field K] [Fintype K]
    (P : ι → Polynomial K) (h c : ι → Prop)

def orderAt (i : ι) := (P i).natDegree
def binarySize (i : ι) := (2:ℝ)^orderAt P i
def binaryF := masses 2 (binarySize P) (orderAt P) h c
def normFactor := primeConstant (binarySize P)*normPhi (binarySize P) h
def slopeSet := univ.filter c
def forced := univ.filter (fun i => binarySize P i = 2 ∧ ¬h i ∧ ¬c i)

structure Places (P : ι → Polynomial K) (h c : ι → Prop) : Prop where
  field : Fintype.card K = 2
  inj : Function.Injective P
  monic : ∀ i, (P i).Monic
  prime : ∀ i, Irreducible (P i)
  coprime : ∀ i, c i → ¬ h i

variable {P h c} (H : Places P h c)
include H

omit [Fintype ι] in
theorem sizeBinary (i : ι) : 2 ≤ binarySize P i ∧ (binarySize P i = 2 → orderAt P i = 1) := by
  have h : 1 ≤ orderAt P i := (H.prime i).natDegree_pos
  unfold binarySize
  exact ⟨by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h,
    fun e => (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective (by simpa using e)⟩

theorem forceProduct :
    ∃ L : Polynomial K, L.Monic ∧ L.natDegree = (forced P h c).card ∧
      (∀ i ∈ forced P h c, P i ∣ L) ∧ (∀ i, c i → ¬P i ∣ L) := by
  refine ⟨∏ i ∈ forced P h c, P i, monic_prod_of_monic _ _ (fun i _ => H.monic i), ?_,
    (fun i hi => dvd_prod_of_mem P hi), ?_⟩
  · rw [natDegree_prod _ _ (fun i _ => (H.monic i).ne_zero)]
    have he (i : ι) (hi : i ∈ forced P h c) : (P i).natDegree = 1 :=
      (sizeBinary H i).2 (mem_filter.mp hi).2.1
    rw [sum_congr rfl he]
    simp
  · intro i hi hd
    obtain ⟨j,hj,hij⟩ := (H.prime i).prime.exists_mem_finset_dvd hd
    have eq := H.inj (eq_of_monic_of_associated (H.monic i) (H.monic j)
      ((H.prime i).associated_of_dvd (H.prime j) hij))
    subst j
    exact (mem_filter.mp hj).2.2.2 hi

theorem S_nonneg (x : ι → Prop) : 0 ≤ S (binarySize P) c x := by
  apply prod_nonneg
  intro i _
  have hq := (sizeBinary H i).1
  have hr := ratio_ge hq
  have hb := (base_range hq).1
  unfold factor
  split_ifs <;> linarith

theorem norm_ge (x : ι → Prop) : 1 ≤ normPhi (binarySize P) x :=
  by
    unfold normPhi
    rw [← prod_const_one (s := (univ : Finset ι))]
    apply prod_le_prod₀ (fun _ _ => zero_le_one)
    intro i _
    split
    · exact ratio_ge (sizeBinary H i).1
    norm_num

theorem normFactor_pos : 0 < normFactor P h := by
  have h1 := constant_pos _ (fun i => (sizeBinary H i).1)
  have h2 := norm_ge H h
  unfold normFactor
  positivity

theorem massComparison (n : ℕ) [Fintype (Monics K n)] :
    normFactor P h*((∑ u : Monics K n,
      avoid (slopeSet c) (fun (u : Monics K n) i => P i ∣ u.1) u)*normPhi (binarySize P) c) ≤
    coeff ((forced P h c).card+n) (binaryF P h c) := by
  let r := (forced P h c).card+n
  let : Fintype (Monics K r) := Fintype.ofEquiv _ (monicEquiv K r).symm
  obtain ⟨L,hL,hdeg,hlin,hcop⟩ := forceProduct H
  let f (u : Monics K n) : Monics K r := ⟨L*u.1,hL.mul u.2.1,by
    rw [natDegree_mul hL.ne_zero u.2.1.ne_zero,hdeg,u.2.2]⟩
  have eq := polynomial_masses P H.inj H.monic H.prime h c r
  rw [H.field, Nat.cast_ofNat] at eq
  refine le_trans ?_ eq.le
  let v (y : Monics K r) := S (binarySize P) c (fun i => h i ∨ P i ∣ y.1)
  have hf : Function.Injective f := fun _ _ e =>
    Subtype.ext (mul_left_cancel₀ hL.ne_zero (congrArg Subtype.val e))
  have hs := sum_le_sum_of_subset_of_nonneg (f := v) (subset_univ (univ.image f))
    (fun y _ _ => S_nonneg H _)
  rw [sum_image hf.injOn] at hs
  refine le_trans ?_ hs
  rw [sum_mul,mul_sum]
  apply sum_le_sum
  intro u _
  by_cases ht : ∃ i ∈ slopeSet c, P i ∣ u.1
  · obtain ⟨i,hi,hd⟩ := ht
    have z : avoid (slopeSet c) (fun (u : Monics K n) i => P i ∣ u.1) u = 0 :=
      prod_eq_zero hi (by simp [hd])
    rw [z,zero_mul,mul_zero]
    exact S_nonneg H _
  have z : avoid (slopeSet c) (fun (u : Monics K n) i => P i ∣ u.1) u = 1 :=
    prod_eq_one (fun i hi => by simp [show ¬ P i ∣ u.1 from fun hd => ht ⟨i,hi,hd⟩])
  rw [z,one_mul]
  refine slope_lower _ (fun i => (sizeBinary H i).1) h c (fun i => h i ∨ P i ∣ L*u.1)
    (fun _ => Or.inl) ?_ ?_
  · rintro i hi (h'|h')
    · exact H.coprime i hi h'
    exact ht ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩, ((H.prime i).prime.dvd_or_dvd h').resolve_left
      (hcop i hi)⟩
  intro i he hc
  by_cases hh : h i
  · exact Or.inl hh
  exact Or.inr (dvd_mul_of_dvd_left (hlin i (mem_filter.mpr ⟨mem_univ _,he,hh,hc⟩)) _)

theorem firstSlope :
    normFactor P h ≤ coeff (forced P h c).card (binaryF P h c) := by
  let : Fintype (Monics K 0) := Fintype.ofEquiv _ (monicEquiv K 0).symm
  have he (u : Monics K 0) :
      avoid (slopeSet c) (fun (u : Monics K 0) i => P i ∣ u.1) u = 1 := by
    apply prod_eq_one
    intro i _
    have ne : ¬P i ∣ u.1 := fun e =>
      not_le.mpr (H.prime i).natDegree_pos ((natDegree_le_of_dvd e u.2.1.ne_zero).trans_eq u.2.2)
    simp [ne]
  have ht := massComparison H 0
  simp only [he, sum_const,card_univ,monic_card,pow_zero,one_smul,one_mul,Nat.add_zero] at ht
  exact le_trans (le_mul_of_one_le_right (normFactor_pos H).le (norm_ge H c)) ht

theorem largeSlope (g : ℕ) (hg : 30 ≤ g)
    (deg : ∑ i ∈ slopeSet c, orderAt P i ≤ g) (lin : (forced P h c).card ≤ 2) :
    normFactor P h / 16 ≤ forward (binaryF P h c) g (-1) := by
  have pc : CountBound 2 (orderAt P) (slopeSet c) := by
    rw [← H.field]
    exact prime_count H.inj.injOn (fun i _ => H.monic i) (fun i _ => H.prime i)
  let n := g - 1 - (forced P h c).card
  let : Fintype (Monics K n) := Fintype.ofEquiv _ (monicEquiv K _).symm
  have slots := factorSlots _ _ (fun i => (H.prime i).natDegree_pos) pc g deg hg
  have hc := countLower (slopeSet c) (fun (u : Monics K n) i => P i ∣ u.1) (orderAt P) n
    (fun i => (H.prime i).natDegree_pos) (by unfold n; omega)
    (fun t _ => countsBinary H.field P H.inj H.monic H.prime n t)
  have hp := (normFactor_pos H).le
  have hcomp := massComparison H n
  rw [normPhi,← prod_filter] at hcomp
  have hlow := (mul_le_mul_of_nonneg_left hc hp).trans hcomp
  unfold forward read
  rw [ite_eq_left (by omega : 0 ≤ -1+(g:ℤ)), show (-1+(g:ℤ)).toNat = (forced P h c).card+n by
    unfold n; omega, le_div_iff₀ (by positivity)]
  refine le_trans ?_ hlow
  have h2 := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show g ≤ n+3 by unfold n; omega)
  rw [pow_add] at h2
  linarith only [mul_le_mul_of_nonneg_left h2 hp]

theorem lowZero (r : ℤ) (hr : r < (missing (binarySize P) h : ℤ)) :
    read (binaryF P h (fun _ => False)) r = 0 := by
  unfold binaryF read
  split
  next h' =>
    rw [F_series _ _ (fun i => (sizeBinary H i).1) _ (fun i => (sizeBinary H i).2),
      mul_assoc, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), mul_zero]
  rfl

theorem boundedSlope (g : ℕ) (hg : 1 ≤ g) :
    let r : ℤ := (forced P h c).card - (g:ℤ)
    diagonal (binaryF P h (fun _ => False)) (binaryF P h c) g r ≤ -normFactor P h/2^g := by
  have ht : (forced P h c).card ≤ missing (binarySize P) h := by
    apply card_le_card
    intro i hi
    obtain ⟨hu,he,hh,_⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hu,he⟩,hh⟩
  dsimp only
  rw [residual, lowZero H _ (by omega), zero_sub,forward,sub_add_cancel,read,
    ite_eq_left (by omega), Int.toNat_natCast, neg_div]
  exact neg_le_neg (div_le_div_of_nonneg_right (firstSlope H) (by positivity))

end
end AffineShiftedStrip.Singular

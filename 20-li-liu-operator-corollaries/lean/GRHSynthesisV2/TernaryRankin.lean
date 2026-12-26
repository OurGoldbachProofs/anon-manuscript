module

/- Adapted from GRHSynthesis.TernaryRankin, TernaryOverlap and GRHCanon.TernaryRankin (Apache-2.0).
   Adapts GRHApex.TernaryRankin and GRHDeep.BinaryRankin
   (Apache-2.0). Retain the small-prime divisors in the sixteenth power. -/
public import GRHSynthesis.TernaryOverlap

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesisV2.Ternary
noncomputable section
open Finset GRHPillars GRHApplications.Singular GRHDeep.Binary

set_option maxHeartbeats 3500000
set_option maxRecDepth 4000

/- Euler and tail arguments adapted from GRHApplications.SingularRankin
   (Apache-2.0, @JasperHuwww). Remove small composites before telescoping. -/
lemma euler_lower (m : ℤ) (hm : Even m) {Q : ℕ} (hQ : 2 ≤ Q) :
    13/10 ≤ ∏ p ∈ primesTo Q, (1 + gS m p) := by
  have h2m : (2 : ℤ) ∣ m := even_iff_two_dvd.mp hm
  rw [← mul_prod_erase _ _ (two_mem_primesTo hQ), gS_prime m Nat.prime_two]
  have hg2 : (1 : ℝ) + (if ((2 : ℕ) : ℤ) ∣ m then ((2 : ℕ) : ℝ) - 1 else -1) /
      (((2 : ℕ) : ℝ) - 1) ^ 2 = 2 := by
    rw [ite_eq_left (by exact_mod_cast h2m)]; norm_num
  rw [hg2]
  have hT : ∀ p ∈ (primesTo Q).erase 2, 3 ≤ p := by
    intro p hp
    obtain ⟨hne, hpP⟩ := mem_erase.mp hp
    have := (mem_filter.mp hpP).2.two_le
    omega
  have hlow : ∀ p ∈ (primesTo Q).erase 2,
      1 - 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 + gS m p := by
    intro p hp
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hT p hp
    have hpr := (mem_filter.mp (mem_erase.mp hp).2).2
    rw [gS_prime m hpr]
    have hpos : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by nlinarith
    split_ifs
    · have : 0 ≤ ((p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 := div_nonneg (by linarith) hpos.le
      have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
      linarith
    · rw [neg_div]; linarith
  have h0 : ∀ p ∈ (primesTo Q).erase 2, 0 ≤ 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
    intro p hp
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hT p hp
    have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have hprod := prod_le_prod₀ h0 hlow
  let C : Finset ℕ := {4,6,8,9,10,12,14,15,16,18,20,21,22,24,25,26,27,28,30,32,33,34,35,36,38,39,40,
    42,44,45,46,48,49,50,51,52,54,55,56}
  have hc : ∀ p ∈ C, 3 ≤ p ∧ ¬p.Prime := by unfold C; decide
  have hd : Disjoint C ((primesTo Q).erase 2) :=
    disjoint_left.mpr fun p hp hp' => (hc p hp).2 (mem_filter.mp (mem_erase.mp hp').2).2
  have hhalf := half_le_prod (C ∪ (primesTo Q).erase 2) (fun p hp =>
    (mem_union.mp hp).elim (fun h => (hc p h).1) (hT p))
  rw [prod_union hd] at hhalf
  have hu : (∏ p ∈ C, (1 - 1 / ((p : ℝ) - 1) ^ 2)) ≤ 10/13 := by
    norm_num [C, prod_insert]
  linarith only [hprod,hhalf,mul_le_mul_of_nonneg_right hu (prod_nonneg h0)]

lemma singular_ge_rankin (m : ℤ) (hm : Even m) {Q : ℕ} (hQ : 2 ≤ Q) :
    13/10 - (1 / Real.sqrt Q) * ∏ p ∈ primesTo Q, (1 + |gS m p| * Real.sqrt p) ≤
      ∑ q ∈ Icc 1 Q, gS m q := by
  rw [trunc_eq]
  set D := (∏ p ∈ primesTo Q, p).divisors with hD
  have hQ0 : (0 : ℝ) < Real.sqrt Q := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < Q by omega))
  have hfull : ∑ d ∈ D, gS m d = ∏ p ∈ primesTo Q, (1 + gS m p) :=
    euler_sum Q (gS m) (isMultiplicative_gS m)
  have hfullA : ∑ d ∈ D, gSq m d = ∏ p ∈ primesTo Q, (1 + |gS m p| * Real.sqrt p) :=
    euler_sum Q (gSq m) (isMultiplicative_gSq m)
  have hsplit := sum_filter_add_sum_filter_not D (· ≤ Q) (fun d => gS m d)
  have htail : |∑ d ∈ D.filter (fun d => ¬ d ≤ Q), gS m d| ≤
      (1 / Real.sqrt Q) * ∑ d ∈ D, gSq m d := by
    calc _ ≤ ∑ d ∈ D.filter (fun d => ¬ d ≤ Q), |gS m d| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ D.filter (fun d => ¬ d ≤ Q), (1 / Real.sqrt Q) * gSq m d := by
          refine sum_le_sum fun d hd => ?_
          have hdQ : Q < d := by have := (mem_filter.mp hd).2; omega
          have hsq : Real.sqrt Q ≤ Real.sqrt d := Real.sqrt_le_sqrt (by exact_mod_cast hdQ.le)
          show |gS m d| ≤ 1 / Real.sqrt Q * (|gS m d| * Real.sqrt d)
          rw [show 1 / Real.sqrt Q * (|gS m d| * Real.sqrt d) =
            |gS m d| * (Real.sqrt d / Real.sqrt Q) by ring]
          have : 1 ≤ Real.sqrt d / Real.sqrt Q := by rw [le_div_iff₀ hQ0]; linarith
          nlinarith [abs_nonneg (gS m d)]
      _ ≤ ∑ d ∈ D, (1 / Real.sqrt Q) * gSq m d := by
          refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun d _ _ => ?_
          show 0 ≤ 1 / Real.sqrt Q * (|gS m d| * Real.sqrt d)
          positivity
      _ = (1 / Real.sqrt Q) * ∑ d ∈ D, gSq m d := by rw [mul_sum]
  have hE := euler_lower m hm hQ
  rw [hfullA] at htail
  have := le_abs_self (∑ d ∈ D.filter (fun d => ¬ d ≤ Q), gS m d)
  linarith

theorem sixteenth_power (x : ℝ) (hx : 29 ≤ x) :
    (1 + 1/(x-1) * Real.sqrt x)^16 ≤ x := by
  have hx0 : 0 < x-1 := by linarith
  have hs : Real.sqrt x ≤ 1/5 * (x-1) := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith only [hx, sq_nonneg (x-29)]⟩
  refine (pow_le_pow_left₀ (by positivity) (show 1 + 1/(x-1) * Real.sqrt x ≤ 6/5 by
    rw [div_mul_eq_mul_div, one_mul, ← le_sub_iff_add_le', div_le_iff₀ hx0]
    linarith only [hs]) 16).trans ?_
  linarith

theorem divisor_factors (m Q : ℕ) (hm : 0 < m) :
    (∏ p ∈ (primesTo Q).filter (fun p : ℕ => (p : ℤ) ∣ (m:ℤ)), localFactor m p)^16 ≤
      (17:ℝ)^16 * m := by
  let P := (primesTo Q).filter (fun p : ℕ => (p : ℤ) ∣ (m:ℤ))
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ (p:ℤ) ∣ (m:ℤ) := by
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact ⟨(mem_filter.mp h).2,h'⟩
  let F := fun p : ℕ => if p = 2 then (5:ℝ)/2 else if p = 3 then 2
    else if p < 11 then 8/5 else 4/3
  let U : Finset ℕ := {2,3,5,7,11,13,17,19,23}
  let G := fun p : ℕ => if p ∈ U then F p ^ 16 / p else 1
  have hu : ∀ p ∈ U, 1 ≤ G p := by
    intro p hp
    simp only [U,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [G,U,F]
  have hv (p : ℕ) (hp : p ∈ P) : (localFactor m p)^16 ≤ G p * p := by
    obtain ⟨hpr,hd⟩ := hP p hp
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast hpr.two_le
    rw [factor_at_divisor m p hpr hd]
    by_cases h : p ∈ U
    · unfold G
      rw [ite_eq_left h,div_mul_cancel₀ _ (by linarith : (p:ℝ) ≠ 0)]
      have h₀ : 0 < (p:ℝ)-1 := by linarith
      apply pow_le_pow_left₀ (by positivity)
      rw [div_mul_eq_mul_div, one_mul, ← le_sub_iff_add_le', div_le_iff₀
        (by linarith : 0 < (p:ℝ)-1),Real.sqrt_le_iff]
      simp only [U,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [F]
    · unfold G
      rw [ite_eq_right h,one_mul]
      apply sixteenth_power
      have hk : 29 ≤ p := by
        by_contra! hlt
        unfold U at h
        interval_cases p <;> first | exact (h (by decide)).elim | exact (by contradiction)
      exact_mod_cast hk
  have hprod : (∏ p ∈ P, G p) ≤ 17^16 := by
    have hh : (∏ p ∈ P ∩ U, G p) = ∏ p ∈ P, G p := by
      refine prod_subset inter_subset_left fun p hp hn => ?_
      exact ite_eq_right (fun h => hn (mem_inter.mpr ⟨hp,h⟩))
    rw [← hh]
    refine (prod_le_prod_of_subset_of_one_le₀ inter_subset_right
      (fun p hp => zero_le_one.trans (hu p (mem_inter.mp hp).2)) (fun p hp _ => hu p hp)).trans ?_
    norm_num [U, G, F,prod_insert]
  have hs : P ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨hpr,hd⟩ := hP p hp
    exact Nat.mem_primeFactors.mpr ⟨hpr,Int.natCast_dvd_natCast.mp hd,hm.ne'⟩
  rw [← prod_pow]
  refine (prod_le_prod₀ (fun p _ => by positivity) hv).trans ?_
  rw [prod_mul_distrib,← Nat.cast_prod]
  exact mul_le_mul hprod (Nat.cast_le.mpr (Nat.le_of_dvd hm
    (dvd_trans (prod_dvd_prod_of_subset _ _ id hs) (Nat.prod_primeFactors_dvd m)))) (by positivity)
    (by positivity)

/-- No dependence on the number of distinct prime factors remains. -/
theorem rankin_error (Q m : ℕ) (hQ : (591*10^10) ≤ Q) (hm : 0 < m)
    (hu : m ≤ 32*Q^2) (he : Even m) :
    (1 / Real.sqrt Q) * ∏ p ∈ primesTo Q, localFactor m p ≤ 3/400 := by
  let P := (primesTo Q).filter (fun p : ℕ => (p : ℤ) ∣ (m:ℤ))
  let A := ∏ p ∈ P, localFactor m p
  have hA : 0 ≤ A := prod_nonneg fun p _ => (factor_pos m p).le
  have hQ' : (591*(10:ℝ)^10) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0:ℝ) < Real.sqrt Q := Real.sqrt_pos.mpr (by linarith)
  have hu' : (m:ℝ) ≤ 32*(Q:ℝ)^2 := by exact_mod_cast hu
  have hb : 2800 * A ≤ Real.sqrt Q := by
    apply (pow_le_pow_iff_left₀ (by positivity) hQ0.le (by decide : (16:ℕ) ≠ 0)).mp
    rw [mul_pow, show 16 = 2 * 8 by rfl, pow_mul (Real.sqrt _), Real.sq_sqrt (Nat.cast_nonneg _)]
    have hd : A^16 ≤ (17:ℝ)^16 * m := divisor_factors m Q hm
    calc
      _ ≤ 2800^16 * ((17:ℝ)^16 * (32*(Q:ℝ)^2)) :=
        mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_left hu' (by positivity)))
          (by norm_num)
      _ = (2800^16 * (17:ℝ)^16 * 32) * (Q:ℝ)^2 := by ring
      _ ≤ (Q:ℝ)^6 * (Q:ℝ)^2 := by
        have ha := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (591*10^10)) hQ' 6
        exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) ha) (sq_nonneg _)
      _ = (Q:ℝ)^8 := by ring
  rw [← prod_filter_mul_prod_filter_not (primesTo Q) (fun p : ℕ => (p : ℤ) ∣ (m:ℤ)),
    one_div_mul_eq_div, div_le_div_iff₀ hQ0 (by norm_num)]
  have hh : (∏ p ∈ (primesTo Q).filter (fun p : ℕ => ¬ (p:ℤ) ∣ (m:ℤ)), localFactor m p) ≤ 21 :=
    coprime_factors m he.natCast Q
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hA)
    (by norm_num : (0:ℝ) ≤ 400)).trans (by linarith only [hb])

theorem singular_explicit (N : ℕ) (hN : (591*10^10)^2 ≤ N) (m : ℕ)
    (hl : 4*N ≤ m) (hu : m ≤ 8*N) (hm : Even m) :
    (517:ℝ)/400 ≤ (∑ q ∈ Icc 1 (Nat.sqrt N), ∑ a ∈ GRHApplications.residues q,
      centre q a ^ 2 * phase (-(m:ℝ) * ((a:ℝ)/q))).re := by
  have hQ := Nat.le_sqrt'.mpr (show ((591*10^10))^2 ≤ N from hN)
  have hQ2 : 2 ≤ N.sqrt := le_trans (by norm_num) hQ
  have hN0 : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hmQ : m ≤ 32 * (Nat.sqrt N)^2 := by
    have hle := Nat.lt_succ_sqrt N
    have hsq := Nat.mul_le_mul (by omega : N.sqrt.succ ≤ 2*N.sqrt)
      (by omega : N.sqrt.succ ≤ 2*N.sqrt)
    nlinarith only [hu, hle, hsq]
  unfold GRHApplications.residues
  rw [centre_sum, singular_sum_eq, Complex.ofReal_re]
  refine le_trans ?_ (singular_ge_rankin m hm.natCast hQ2)
  exact le_sub_comm.mp (by
    rw [show (13:ℝ)/10-517/400 = 3/400 by norm_num]
    exact rankin_error _ _ hQ (by omega) hmQ hm)


open GRHDeep.Weighted
open GRHApplications (block coeff exceptions freq_cont)
open scoped ComplexConjugate Classical
open GRHSynthesis.Ternary (centered_square)

def antideriv (x : ℝ) := x^5/10 - x^4/2 + 2*x^3/3 - 4*x/15

theorem fourth (r : ℕ) (d : ℝ) :
    (∑ j ∈ range r, (2*(j:ℝ)-d)^4) =
      antideriv (2*r-d) - antideriv (-d) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ,ih]
    push_cast
    unfold antideriv
    ring

theorem overlap_point {N m i : ℕ} (hN : 100000 ≤ N) (hl : 6*N-7 ≤ m)
    (hu : m ≤ 8*N) (hi : i ≤ m) :
    ((5759/10:ℝ)*(N:ℝ)^4 - 5201/100*(N:ℝ)^2*(2*i-(m:ℝ))^2 + (2*i-(m:ℝ))^4) / (1600 * (N:ℝ)^4) ≤
      weight N i * weight N (m-i : ℕ) := by
  have hn : (100000:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0:ℝ) < N := by linarith
  let s := (m:ℝ) - 7*N
  let t := 2*i - (m:ℝ)
  have hs : |s| ≤ (10001/10000)*(N:ℝ) := by
    have hm : (6:ℝ)*N ≤ m + 7 := by exact_mod_cast (show 6*N ≤ m+7 by omega)
    have hm' : (m:ℝ) ≤ 8*N := by exact_mod_cast hu
    unfold s
    rw [abs_le]
    constructor <;> linarith
  have hs' : s^2 ≤ 1001/1000 * (N:ℝ)^2 := by
    have ha := pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [sq_abs] at ha
    linarith only [ha, sq_nonneg (N:ℝ)]
  have he : (weight N i * weight N (m-i : ℕ)) * (1600 * (N:ℝ)^4) =
      (25*(N:ℝ)^2 - s^2)^2 - (50*(N:ℝ)^2 + 2*s^2)*t^2 + t^4 := by
    rw [weight,weight,Nat.cast_sub hi]
    unfold s t
    field_simp
    ring
  rw [div_le_iff₀ (by positivity), he]
  have hb := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 23999/1000 * (N:ℝ)^2)
    (show 23999/1000 * (N:ℝ)^2 ≤ 25*(N:ℝ)^2-s^2 by linarith only [hs']) 2
  change 5759/10*(N:ℝ)^4 - 5201/100*(N:ℝ)^2*t^2 + t^4 ≤ _
  linarith only [hb, mul_le_mul_of_nonneg_right hs' (sq_nonneg t),
    show 0 ≤ (N:ℝ)^4 by positivity, show 0 ≤ t^4 by positivity,
    show 0 ≤ (N:ℝ)^2*t^2 by positivity]

/-- Keeping the fourth moment allows an almost full interval in the overlap. -/
theorem pairMass_lower {N m : ℕ} (hN : 100000 ≤ N) (hl : 6*N-7 ≤ m) (hu : m ≤ 8*N) :
    (8733:ℝ)/10000 * N ≤ pairMass N m := by
  let r := 4*N-8
  let a := (m-r)/2
  let f := fun i j : ℕ => if i+j = m then weight N i * weight N j else 0
  have h16 : 16 ≤ N := by omega
  have hf (i : ℕ) (hi : i ∈ block N) (j : ℕ) (hj : j ∈ block N) : 0 ≤ f i j := by
    unfold f
    split
    · exact mul_nonneg (weight_mem h16 hi).1 (weight_mem h16 hj).1
    exact le_rfl
  let I := (range r).image (a+·)
  have hA : 2*a+r = m ∨ 2*a+r+1 = m := by unfold a r; omega
  have hr : (r:ℝ) = 4*N-8 := by
    unfold r
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  have hr' : r = 4*N-8 := rfl
  have hs : I ⊆ block N := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have := mem_range.mp hj
    exact mem_Icc.mpr (by omega)
  let d := (m:ℝ)-2*a
  have hn : (100000:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0:ℝ) < N := by linarith
  have hd : d = r ∨ d = (r:ℝ)+1 := by
    rcases hA with h|h
    · left; unfold d; rw [← h]; push_cast; ring
    · right; unfold d; rw [← h]; push_cast; ring
  have h2 := mul_le_mul_of_nonneg_right hn hn0.le
  have h3 := mul_le_mul_of_nonneg_right hn (sq_nonneg (N:ℝ))
  have h4 := mul_le_mul_of_nonneg_right hn (pow_nonneg hn0.le 3)
  have h5 := mul_le_mul_of_nonneg_right hn (pow_nonneg hn0.le 4)
  have he : (∑ j ∈ range r, (2*(j:ℝ)-d)^2) ≤ 64/3 * (N:ℝ)^3 := by
    rw [centered_square]
    rcases hd with h'|h' <;> rw [h',hr] <;> linarith only [h2,hn]
  have he' : 2047/10 * (N:ℝ)^5 ≤ (∑ j ∈ range r, (2*(j:ℝ)-d)^4) := by
    rw [fourth]
    unfold antideriv
    rcases hd with h'|h' <;> rw [h',hr] <;>
      linarith only [h2,h3,h4,h5,hn]
  calc
    _ ≤ ∑ j ∈ range r, ((5759:ℝ)/10*(N:ℝ)^4 - 5201/100*(N:ℝ)^2*(2*j-d)^2 + (2*j-d)^4) /
        (1600 * (N:ℝ)^4) := by
      rw [← sum_div,sum_add_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
        ← mul_sum,le_div_iff₀ (by positivity),hr]
      linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (N:ℝ)),h5,he',
        show 0 ≤ (N:ℝ)^5 by positivity]
    _ ≤ ∑ i ∈ I, ∑ j ∈ block N, f i j := by
      unfold I
      rw [sum_image (by intro x _ y _ h; exact Nat.add_left_cancel h)]
      refine sum_le_sum fun j hj => ?_
      have h' := mem_range.mp hj
      have hi : a+j ∈ I := mem_image.mpr ⟨j,hj,rfl⟩
      have hk : m-(a+j) ∈ block N := mem_Icc.mpr (by omega)
      refine le_trans ?_ (single_le_sum (hf _ (hs hi)) hk)
      unfold f
      rw [ite_eq_left (show a+j+(m-(a+j))=m by omega)]
      refine le_trans ?_ (overlap_point hN hl hu (by omega))
      rw [Nat.cast_add, show 2*((a:ℝ)+j)-m = 2*j-d by unfold d; ring]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun i hi _ => sum_nonneg (hf i hi))

theorem coefficient (N : ℕ) (hN : (591*10^10)^2 ≤ N) (m : ℕ) (hm : m ∈ exceptions (6*N-7) (8*N)) :
    11285/10000 * (N:ℝ) ≤ ‖coeff (discrepancy N) m‖ := by
  obtain ⟨hm', he, hn⟩ := mem_filter.mp hm
  obtain ⟨hl, hu⟩ := mem_Icc.mp hm'
  have hs := singular_explicit N hN m (by omega) hu he
  have hz : coeff (discrepancy N) m =
      coeff (modelSquare N) m - coeff (fun x => primeSum N x ^ 2) m := by
    simp only [discrepancy, coeff, sub_mul]
    have hc := Complex.continuous_conj.comp (freq_cont m)
    exact intervalIntegral.integral_sub (((modelSquare_cont N).mul hc).intervalIntegrable _ _)
      ((((prime_cont N).pow 2).mul hc).intervalIntegrable _ _)
  rw [hz, coeff_prime_zero hn, sub_zero, coeff_modelSquare]
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.re_ofReal_mul]
  have hpair := pairMass_lower (show 100000 ≤ N by omega) hl hu
  refine le_trans ?_ (mul_le_mul hpair hs (by norm_num) (le_trans (by positivity) hpair))
  linarith only [Nat.cast_nonneg (α := ℝ) N]

end
end GRHSynthesisV2.Ternary

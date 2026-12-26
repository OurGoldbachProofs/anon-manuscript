module

public import GRHDeep.ExplicitBinary
public import GRHDeep.BinaryThree
public import GRHApplications.LinnikInterval

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeep
noncomputable section
open GRHPillars GRHApplications Finset Filter
open scoped Topology Classical

namespace Binary

/-- The short-interval existence statement can use a fixed second summand. -/
theorem shift_three (hg : PrimitiveGRH) (X : ℝ) (hx : 1 ≤ X) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ X < (p:ℝ) + 3 ∧
      (p:ℝ) + 3 ≤ X + 10^19 * Real.sqrt X * Real.log (3*X)^2 := by
  have hL := Linnik.one_le_log_three_mul hx
  have hs := Real.one_le_sqrt.mpr hx
  by_cases h : 4 ≤ X
  · let n := ⌊X⌋₊
    have hn : 4 ≤ n := Nat.le_floor (by simpa)
    have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
    have hnX : (n:ℝ) ≤ X := Nat.floor_le (by linarith)
    let w := 10^19 * Real.sqrt n * Real.log n ^ 2
    obtain ⟨p,hp,hl,hu⟩ := proved_prime_short_interval hg n ⌈w⌉₊ hn (Nat.le_ceil _)
    have hpx : X < (p:ℝ) := (Nat.floor_lt (by linarith)).mp hl
    refine ⟨p,hp,hp.odd_of_ne_two (by omega),by linarith,?_⟩
    have hlog : Real.log n + 1 ≤ Real.log (3*X) := by
      rw [Real.log_mul (by norm_num) (by linarith)]
      linarith only [Real.log_le_log (by positivity) hnX, Real.log_three_gt_d9]
    have hnL := one_le_log hn'
    have hcost : w + 4 ≤ 10^19 * Real.sqrt X * Real.log (3*X)^2 := by
      calc
        _ ≤ 10^19 * Real.sqrt X * Real.log n^2 + 4 := by unfold w; gcongr
        _ ≤ 10^19 * Real.sqrt X * (Real.log n + 1)^2 := by
          linarith only [hs,show 0 ≤ Real.sqrt X * Real.log n by positivity]
        _ ≤ _ := by gcongr
    have hu' : (p:ℝ) ≤ n + (⌈w⌉₊:ℝ) := by exact_mod_cast hu
    linarith only [hu', hnX, Nat.ceil_lt_add_one (by unfold w; positivity : 0 ≤ w), hcost]
  have hcost := one_le_mul_of_one_le_of_one_le hs (one_le_pow₀ (n := 2) hL)
  refine ⟨3,Nat.prime_three,by decide,?_,?_⟩ <;> push_cast <;> linarith

end Binary

/-- A Goldbach number in each indicated real interval, for all X ≥ 1. -/
theorem binary_goldbach_short_interval (hg : PrimitiveGRH) (X : ℝ) (hx : 1 ≤ X) :
    ∃ N : ℕ, X < N ∧ (N:ℝ) ≤ X + 10^19 * Real.sqrt X * Real.log (3*X)^2 ∧ Even N ∧
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + q := by
  obtain ⟨p,hp,ho,hl,hu⟩ := Binary.shift_three hg X hx
  refine ⟨p+3, ?_, ?_, ho.add_odd (by decide), p, 3, hp, Nat.prime_three, rfl⟩
  · push_cast; exact hl
  · push_cast; exact hu

namespace Binary

/-- All even integers in the closed real interval [X,X+H]. -/
def evens (X H : ℝ) : Finset ℕ := (Icc ⌈X⌉₊ ⌊X+H⌋₊).filter Even

def represented (X H : ℝ) : Finset ℕ :=
  (evens X H).filter (fun n => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q)

theorem count_partition (X H : ℝ) :
    (represented X H).card + (exceptions ⌈X⌉₊ ⌊X+H⌋₊).card = (evens X H).card := by
  have hp := card_filter_add_card_filter_not (s := evens X H)
    (fun n => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q)
  unfold represented
  simpa only [exceptions, evens, filter_filter] using hp

theorem even_count {X H : ℝ} (hx : 0 ≤ X) (hh : 4 ≤ H) :
    H ≤ 4 * ((evens X H).card : ℝ) := by
  let a := ⌈X/2⌉₊
  let b := ⌊(X+H)/2⌋₊
  have he : (Icc a b).card ≤ (evens X H).card := by
    apply card_le_card_of_injOn (fun k => 2*k)
    · intro k hk
      obtain ⟨h1,h2⟩ := mem_Icc.mp hk
      change 2*k ∈ evens X H
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.ceil_le.mpr ?_, Nat.le_floor ?_⟩,⟨k,two_mul k⟩⟩
      · push_cast
        linarith only [Nat.le_of_ceil_le (show ⌈X/2⌉₊ ≤ k from h1)]
      · have hu : (k:ℝ) ≤ (X+H)/2 :=
          (Nat.cast_le.mpr h2).trans (Nat.floor_le (by linarith))
        push_cast
        linarith only [hu]
    · intro k _ l _ h
      exact Nat.eq_of_mul_eq_mul_left (by decide) h
  have ha : (a:ℝ) < X/2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hb : (X+H)/2 < (b:ℝ) + 1 := Nat.lt_floor_add_one _
  have hab : a ≤ b + 1 := by
    exact_mod_cast (show (a:ℝ) ≤ b + 1 by linarith)
  have he' : (↑((Icc a b).card) : ℝ) ≤ (evens X H).card := by exact_mod_cast he
  rw [Nat.card_Icc, Nat.cast_sub hab, Nat.cast_add, Nat.cast_one] at he'
  linarith

def scale (k : ℕ) (X : ℝ) := Real.sqrt X * Real.log (3*X)^k

variable {k : ℕ} {C : ℝ}

theorem scale_one (k : ℕ) {X : ℝ} (hx : 1 ≤ X) : 1 ≤ scale k X :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hx)
    (one_le_pow₀ (Linnik.one_le_log_three_mul hx))

theorem scale_double (k : ℕ) {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hu : y ≤ 2*x) :
    scale k y ≤ (2 * 2^k) * scale k x := by
  have hl := Linnik.one_le_log_three_mul hy
  have hr : Real.sqrt y ≤ 2 * Real.sqrt x := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    constructor <;> linarith [Real.sqrt_nonneg x]
  have ht : Real.log (3*y) ≤ 2 * Real.log (3*x) := by
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, ← Real.log_pow]
    apply Real.log_le_log (by linarith)
    nlinarith
  unfold scale
  calc
    _ ≤ 2 * Real.sqrt x * (2 * Real.log (3*x))^k := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- The extra term involving H gives a bound also for H much larger than X. -/
theorem local_exceptions (hC : 0 ≤ C)
    (hb : ∀ n : ℕ, 8 ≤ n → ((exceptions 4 n).card:ℝ) ≤ C * Real.sqrt n * Real.log (3 * (n:ℝ))^k)
    {X H : ℝ} (hx : 8 ≤ X) (hh : 1 ≤ H) :
    ((exceptions ⌈X⌉₊ ⌊X+H⌋₊).card : ℝ) ≤ (2 * 2^k) * C * (scale k X + scale k H) := by
  let u := ⌊X+H⌋₊
  have hx' : 4 ≤ ⌈X⌉₊ := by
    exact_mod_cast (show (4:ℝ) ≤ ⌈X⌉₊ by linarith [Nat.le_ceil X])
  have h8 : 8 ≤ u := Nat.le_floor (by push_cast; linarith)
  have hu : (1:ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u by omega)
  have hf : (u:ℝ) ≤ X+H := Nat.floor_le (by linarith)
  have hx1 : 1 ≤ X := by linarith
  have hsub : exceptions ⌈X⌉₊ u ⊆ exceptions 4 u :=
    filter_subset_filter _ (Icc_subset_Icc hx' le_rfl)
  have hc : scale k u ≤ (2 * 2^k) * (scale k X + scale k H) := by
    rcases le_total H X with h|h
    · exact (scale_double k hx1 hu (by linarith)).trans (by gcongr; linarith [scale_one k hh])
    · exact (scale_double k hh hu (by linarith)).trans (by gcongr; linarith [scale_one k hx1])
  calc
    _ ≤ ((exceptions 4 u).card:ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ C * scale k u := by
      rw [scale, ← mul_assoc]
      exact hb u h8
    _ ≤ C * ((2 * 2^k) * (scale k X + scale k H)) := by gcongr
    _ = _ := by ring

theorem scale_ratio (k : ℕ) : Tendsto (fun x : ℝ => scale k x / x) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop k
    (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.const_mul (2^k)
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop 4] with x hx
    have hl := one_le_log (by linarith : 4 ≤ 3*x)
    unfold scale
    positivity
  filter_upwards [eventually_ge_atTop 4] with x hx
  have hl := one_le_log (by linarith : 4 ≤ 3*x)
  have hx0 : 0 < x := by linarith
  have ht := log_three_mul_le hx
  rw [scale, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  calc
    _ ≤ Real.sqrt x * (2 * Real.log x)^k / x := by gcongr
    _ = _ := by rw [mul_pow]; field_simp; rw [Real.sq_sqrt hx0.le, mul_comm]

theorem growing_length {H : ℝ → ℝ} (hh : Tendsto (fun X => H X / scale k X) atTop atTop) :
    Tendsto H atTop atTop := by
  apply tendsto_atTop_mono' _ _ hh
  filter_upwards [eventually_ge_atTop 1, hh.eventually (eventually_ge_atTop 0)] with X hx hr
  have hs := scale_one k hx
  exact (le_mul_of_one_le_right hr hs).trans_eq (div_mul_cancel₀ _ (by linarith))

theorem exception_density (hC : 0 ≤ C)
    (hb : ∀ n : ℕ, 8 ≤ n → ((exceptions 4 n).card:ℝ) ≤ C * Real.sqrt n * Real.log (3 * (n:ℝ))^k)
    {H : ℝ → ℝ}
    (hh : Tendsto (fun X => H X / scale k X) atTop atTop) :
    Tendsto (fun X => ((exceptions ⌈X⌉₊ ⌊X + H X⌋₊).card : ℝ) /
      (evens X (H X)).card) atTop (𝓝 0) := by
  have hh' := growing_length hh
  have h := (hh.inv_tendsto_atTop.add ((scale_ratio k).comp hh')).const_mul (4 * ((2 * 2^k) * C))
  rw [add_zero, mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ h
  filter_upwards [eventually_ge_atTop 8, hh'.eventually (eventually_ge_atTop 4)] with X hx hu
  have hs := even_count (by linarith : 0 ≤ X) hu
  have hh0 : 0 < H X := by linarith
  have hc : (0:ℝ) < (evens X (H X)).card := by linarith
  have hm := local_exceptions hC hb hx (show 1 ≤ H X by linarith)
  change _ ≤ 4 * ((2 * 2^k) * C) * ((H X / scale k X)⁻¹ + scale k (H X) / H X)
  rw [inv_div]
  calc
    _ ≤ ((exceptions ⌈X⌉₊ ⌊X + H X⌋₊).card:ℝ) / (H X / 4) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      linarith
    _ ≤ (2 * 2^k) * C * (scale k X + scale k (H X)) / (H X / 4) := by gcongr
    _ = _ := by ring

theorem density_of_bound (hC : 0 ≤ C)
    (hb : ∀ n : ℕ, 8 ≤ n → ((exceptions 4 n).card:ℝ) ≤ C * Real.sqrt n * Real.log (3 * (n:ℝ))^k)
    (H : ℝ → ℝ)
    (hh : Tendsto (fun X => H X / scale k X) atTop atTop) :
    Tendsto (fun X => ((represented X (H X)).card:ℝ) /
      (evens X (H X)).card) atTop (𝓝 1) := by
  have ht := (exception_density hC hb hh).const_sub 1
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 8, (growing_length hh).eventually
    (eventually_ge_atTop 4)] with X hx hu
  have hs := even_count (by linarith : 0 ≤ X) hu
  have hc : (0:ℝ) < (evens X (H X)).card := by linarith
  have ht' : ((represented X (H X)).card:ℝ) + (exceptions ⌈X⌉₊ ⌊X + H X⌋₊).card =
      (evens X (H X)).card := by exact_mod_cast count_partition X (H X)
  field_simp
  linarith only [ht']

end Binary

/-- Density among the actual even integers, with both endpoints included.
The window length has no upper restriction. -/
theorem binary_goldbach_density_one (hg : PrimitiveGRH) (H : ℝ → ℝ)
    (hh : Tendsto (fun X => H X / (Real.sqrt X * Real.log (3*X)^5)) atTop atTop) :
    Tendsto (fun X => ((Binary.represented X (H X)).card:ℝ) /
      (Binary.evens X (H X)).card) atTop (𝓝 1) :=
  Binary.density_of_bound (by positivity) (binary_goldbach_exceptional_explicit hg) H hh

/-- With the weighted comparison the sufficient length loses only three powers of log. -/
theorem binary_goldbach_density_one_three (hg : PrimitiveGRH) (H : ℝ → ℝ)
    (hh : Tendsto (fun X => H X / (Real.sqrt X * Real.log (3*X)^3)) atTop atTop) :
    Tendsto (fun X => ((Binary.represented X (H X)).card:ℝ) /
      (Binary.evens X (H X)).card) atTop (𝓝 1) :=
  Binary.density_of_bound (by positivity) (binary_goldbach_exceptional_three hg) H hh

end
end GRHDeep

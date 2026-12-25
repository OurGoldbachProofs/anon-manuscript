module

public import GRHApplications.Exceptions
public import GRHPillars.APProjection

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! # Summing dyadic exceptional sets and representing odd targets -/

namespace GRHApplications
noncomputable section
open Finset Filter GRHPillars
open scoped Classical

/-- The two closed ranges may meet at `4N`. Double counting that endpoint
only enlarges the upper bound. -/
theorem exceptions_split (X N : ℕ) (hx : X ≤ 8*N) :
    (exceptions 4 X).card ≤ (exceptions 4 (4*N)).card + (exceptions (4*N) (8*N)).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro m hm
  obtain ⟨hi, hb⟩ := mem_filter.mp hm
  obtain ⟨hl, hu⟩ := mem_Icc.mp hi
  rcases le_total m (4*N) with h | h
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hl, h⟩, hb⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨h, hu.trans hx⟩, hb⟩)

/-- Taking `N = ⌈X/8⌉` leaves a shorter prefix ending at `4N`. For `X ≥ 64`
its square-root factor is at most three quarters of the original. -/
theorem binary_global (h : BlockEstimate) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 8 ≤ X →
      ((exceptions 4 X).card : ℝ) ≤ C * Real.sqrt X * Real.log (3 * (X:ℝ)) ^ 5 := by
  obtain ⟨C, hC, N₀, hblock⟩ := h
  let M := max 64 (8*N₀)
  let D := max (4*C) (M : ℝ)
  have hD : 0 < D := lt_max_of_lt_left (by positivity)
  refine ⟨D, hD, ?_⟩
  intro X
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    intro hx
    have hxR : (8 : ℝ) ≤ X := by exact_mod_cast hx
    have hl : 1 ≤ Real.log (3 * (X:ℝ)) := one_le_log (by linarith)
    by_cases hXM : X ≤ M
    · have hcard : (exceptions 4 X).card ≤ X := by
        refine le_trans (card_filter_le _ _) ?_
        rw [Nat.card_Icc]
        omega
      have hs : 1 ≤ Real.sqrt X := (Real.le_sqrt zero_le_one (by positivity)).mpr (by linarith)
      calc
        _ ≤ (M : ℝ) := by exact_mod_cast hcard.trans hXM
        _ ≤ D := le_max_right _ _
        _ = D * 1 * 1 := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hs hD.le)
          (one_le_pow₀ hl) zero_le_one (by positivity)
    have hx64 : 64 < X := lt_of_le_of_lt (le_max_left _ _) (lt_of_not_ge hXM)
    have hxN : 8*N₀ < X := lt_of_le_of_lt (le_max_right _ _) (lt_of_not_ge hXM)
    let N := (X + 7) / 8
    have hN : 8 ≤ N := by unfold N; omega
    have hN₀ : N₀ ≤ N := by unfold N; omega
    have hx8 : X ≤ 8*N := by unfold N; omega
    have h4x : 16*(4*N) ≤ 9*X := by unfold N; omega
    have hs : Real.sqrt (↑(4*N : ℕ)) ≤ (3/4) * Real.sqrt X := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have he : (16:ℝ) * ↑(4*N : ℕ) ≤ 9 * X := by exact_mod_cast h4x
      linarith
    have logs (m : ℕ) (hm : 8 ≤ m) (hu : m ≤ X) :
        0 ≤ Real.log (3 * (m:ℝ)) ∧ Real.log (3 * (m:ℝ)) ≤ Real.log (3 * (X:ℝ)) := by
      have hmr : (8 : ℝ) ≤ m := by exact_mod_cast hm
      refine ⟨Real.log_nonneg (by linarith), Real.log_le_log (by positivity) ?_⟩
      gcongr
    obtain ⟨hl4, hu4⟩ := logs (4*N) (by omega) (by omega)
    obtain ⟨hlN, huN⟩ := logs N hN (by omega)
    have hsum := exceptions_split X N hx8
    have hc : C ≤ D/4 := by linarith only [show 4*C ≤ D from le_max_left _ _]
    have hn : Real.sqrt N ≤ Real.sqrt X :=
      Real.sqrt_le_sqrt (by exact_mod_cast (show N ≤ X by omega))
    calc
      _ ≤ ((exceptions 4 (4*N)).card : ℝ) + (exceptions (4*N) (8*N)).card :=
        by exact_mod_cast hsum
      _ ≤ D * Real.sqrt (↑(4*N : ℕ)) * Real.log (3 * ↑(4*N : ℕ)) ^ 5 +
          C * Real.sqrt N * Real.log (3 * (N:ℝ)) ^ 5 :=
        add_le_add (ih (4*N) (by omega) (by omega)) (hblock N hN₀)
      _ ≤ D * (3/4 * Real.sqrt X) * Real.log (3 * (X:ℝ)) ^ 5 +
          D/4 * Real.sqrt X * Real.log (3 * (X:ℝ)) ^ 5 := by gcongr
      _ = _ := by ring

/-- The primes up to `N-4` outnumber both the exceptional set and the
additional prime `2`. The comparison uses only Chebyshev's lower bound. -/
theorem prime_count_margin (C : ℝ) (hc : 0 < C) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      C * Real.sqrt N * Real.log (3 * (N:ℝ)) ^ 5 + 1 <
        (Nat.primeCounting (N-4) : ℝ) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ho := isLittleO_log_rpow_rpow_atTop (↑(6:ℕ)) (by norm_num : (0:ℝ) < 1/2)
  have hlim := (ho.const_mul_left ((C+1) * 2^5)).bound (by positivity : 0 < Real.log 2 / 4)
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (8:ℕ), tendsto_natCast_atTop_atTop.eventually hlim]
    with N hN h
  have hx : (8:ℝ) ≤ N := by exact_mod_cast hN
  have h4 : 4 ≤ N - 4 := by omega
  have hy : (4:ℝ) ≤ ↑(N-4 : ℕ) := by exact_mod_cast h4
  have hxl := one_le_log (by linarith : (4:ℝ) ≤ N)
  have hyl := one_le_log hy
  have h3 := one_le_log (by linarith : 4 ≤ 3 * (N:ℝ))
  have hs : 1 ≤ Real.sqrt N := (Real.le_sqrt zero_le_one (by positivity)).mpr (by linarith)
  have hl : Real.log (↑(N-4 : ℕ)) ≤ Real.log (N:ℝ) :=
    Real.log_le_log (by linarith) (by exact_mod_cast Nat.sub_le N 4)
  have he := log_three_mul_le (by linarith : (4:ℝ) ≤ N)
  rw [Real.rpow_natCast, ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)] at h
  refine lt_of_lt_of_le ?_ (Chebyshev.pi_ge_of_four_le h4)
  rw [lt_div_iff₀ (by linarith)]
  have hb : 1 ≤ Real.sqrt N * Real.log (3 * (N:ℝ)) ^ 5 :=
    one_le_mul_of_one_le_of_one_le hs (one_le_pow₀ h3)
  calc
    _ ≤ ((C+1) * Real.sqrt N * Real.log (3 * (N:ℝ)) ^ 5) * Real.log (↑(N-4 : ℕ)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hb]) (by linarith)
    _ ≤ ((C+1) * Real.sqrt N * (2 * Real.log N) ^ 5) * Real.log N := by gcongr
    _ = ((C+1) * 2^5 * Real.log N ^ 6) * Real.sqrt N := by ring
    _ ≤ Real.log 2 / 4 * Real.sqrt N * Real.sqrt N :=
      mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)
    _ = (N:ℝ) / 4 * Real.log 2 := by
      rw [mul_assoc, Real.mul_self_sqrt (by positivity)]
      ring
    _ < ↑(N-4 : ℕ) * Real.log 2 := by
      apply mul_lt_mul_of_pos_right _ h2
      rw [Nat.cast_sub (by omega : 4 ≤ N)]
      push_cast
      linarith

/-- If an odd target has no three-prime representation, subtracting any
odd prime at most `N-4` gives a distinct even exception between `4` and `N`. -/
theorem odd_target_injection {N : ℕ} (hN : 8 ≤ N) (ho : Odd N)
    (h : ¬ ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ N = p₁ + p₂ + p₃) :
    Nat.primeCounting (N-4) ≤ (exceptions 4 N).card + 1 := by
  have h2 : 2 ∈ Nat.primesLE (N-4) := Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩
  rw [← Nat.primesLE_card_eq_primeCounting, ← card_erase_add_one h2]
  refine Nat.add_le_add_right (card_le_card_of_injOn (fun p => N-p) ?_ ?_) 1
  · intro p hp
    obtain ⟨hne, hp'⟩ := mem_erase.mp hp
    obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp'
    change N-p ∈ exceptions 4 N
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, Nat.sub_le _ _⟩,
      Nat.Odd.sub_odd ho (hpr.odd_of_ne_two hne), ?_⟩
    rintro ⟨r, s, hr, hs, he⟩
    exact h ⟨r, s, p, hr, hs, hpr, by omega⟩
  · intro p hp r hr hpr
    have hp' := (Nat.mem_primesLE.mp (mem_erase.mp hp).2).1
    have hr' := (Nat.mem_primesLE.mp (mem_erase.mp hr).2).1
    dsimp only at hpr
    omega

/-- The binary exceptional-set estimate alone implies the asymptotic ternary theorem. -/
theorem ternary_of_blocks (h : BlockEstimate) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Odd N →
      ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ N = p₁ + p₂ + p₃ := by
  obtain ⟨C, hc, he⟩ := binary_global h
  obtain ⟨N₀, hp⟩ := prime_count_margin C hc
  refine ⟨max 8 N₀, ?_⟩
  intro N hN ho
  obtain ⟨h8, h0⟩ := max_le_iff.mp hN
  by_contra hbad
  have hu : (Nat.primeCounting (N-4) : ℝ) ≤ ((exceptions 4 N).card : ℝ) + 1 :=
    by exact_mod_cast odd_target_injection h8 ho hbad
  exact (hp N h0).not_ge (hu.trans (add_le_add_left (he N h8) 1))

end
end GRHApplications

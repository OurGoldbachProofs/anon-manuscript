import AffineShiftedStrip.DensityCounting

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AffineShiftedStrip
open Finset

namespace BinaryDensity
open Polynomial Singular
open scoped Classical

def linear (b : ZMod 2) : Poly := X + C b

theorem linear_degree (b : ZMod 2) : (linear b).natDegree = 1 := natDegree_X_add_C b

theorem linear_prime (b : ZMod 2) : Irreducible (linear b) := by
  apply irreducible_of_degree_eq_one
  rw [degree_eq_natDegree (show linear b ≠ 0 from (monic_X_add_C b).ne_zero),linear_degree]
  simp

theorem linear_dvd (b c : ZMod 2) (hne : b ≠ c) (a : Poly) :
    linear b ∣ linear c * a ↔ linear b ∣ a := by
  have hn : ¬ linear b ∣ linear c := by
    intro hd
    have he := eq_of_monic_of_associated (monic_X_add_C b) (monic_X_add_C c)
      ((linear_prime b).associated_of_dvd (linear_prime c) hd)
    exact hne (C_injective (add_left_cancel he))
  rw [(linear_prime b).prime.dvd_mul,or_iff_right hn]

theorem monic_insert (n : ℕ) (b : ZMod 2) (a : Poly) :
    linear b * a ∈ monics (n+1) ↔ a ∈ monics n := by
  rw [mem_monics,mem_monics]
  by_cases he : a = 0
  · simp [he]
  have hp : (linear b).Monic := monic_X_add_C _
  rw [natDegree_mul hp.ne_zero he,linear_degree,add_comm 1]
  simp [hp.mul (monic_of_nonzero _ he),monic_of_nonzero _ he]

theorem square_insert (n : ℕ) (b : ZMod 2) (a : Poly) :
    linear b * a ∈ sqSet (n+1) ↔ a ∈ sqSet n ∧ ¬ linear b ∣ a := by
  simp only [sqSet,mem_filter,monic_insert,squarefree_mul_iff]
  have he : IsRelPrime (linear b) a ↔ ¬ linear b ∣ a :=
    ⟨fun h => (linear_prime b).coprime_iff_not_dvd.mp h.isCoprime,
     fun h => ((linear_prime b).coprime_iff_not_dvd.mpr h).isRelPrime⟩
  rw [he]
  have hs := (linear_prime b).squarefree
  tauto

theorem insert_bijection (s t : Finset Poly) (b : ZMod 2)
    (h : ∀ a, linear b * a ∈ t ↔ a ∈ s) :
    (t.filter (fun p => linear b ∣ p)).card = s.card := by
  symm
  refine card_bij (fun p _ => linear b * p) (fun p hp =>
    mem_filter.mpr ⟨(h p).mpr hp,dvd_mul_right _ _⟩) ?_ ?_
  · exact fun _ _ _ _ he => mul_left_cancel₀ (linear_prime b).ne_zero he
  · intro p hp
    obtain ⟨a,ha⟩ := (mem_filter.mp hp).2
    exact ⟨a,(h a).mp (ha ▸ (mem_filter.mp hp).1),ha.symm⟩

def cut (s : Finset Poly) (b : ZMod 2) := s.filter (fun p => ¬ linear b ∣ p)
def hit (s : Finset Poly) (b : ZMod 2) := s.filter (fun p => linear b ∣ p)
def semi (n : ℕ) := cut (sqSet n) 0
def free (n : ℕ) := cut (semi n) 1
def admissible (s : Finset Poly) := s.filter fun p => X ∣ p ∧ X+1 ∣ p

theorem admissible_iff (s : Finset Poly) : admissible s = hit (hit s 0) 1 := by
  ext p
  simp [admissible,hit,linear,and_assoc]

theorem binary_all (n : ℕ) :
    (admissible (monics (n+2))).card = 2^n := by
  rw [admissible_iff]
  have he (a : Poly) : linear 1*a ∈ hit (monics (n+2)) 0 ↔ a ∈ hit (monics (n+1)) 0 := by
    simp only [hit,mem_filter,monic_insert,linear_dvd 0 1 zero_ne_one]
  rw [show (hit (hit (monics (n+2)) 0) 1).card = _ from insert_bijection _ _ 1 he]
  exact (insert_bijection _ _ 0 (monic_insert n 0)).trans (count_monics n)

theorem remove_first (n : ℕ) :
    (semi n).card + (semi (n+1)).card = (sqSet (n+1)).card := by
  have he : (hit (sqSet (n+1)) 0).card = (semi n).card :=
    insert_bijection _ _ 0 (by simp only [semi,cut,mem_filter,square_insert,forall_const])
  rw [← he]
  exact card_filter_add_card_filter_not _

theorem remove_second (n : ℕ) :
    (free n).card + (free (n+1)).card = (semi (n+1)).card := by
  have he : (hit (semi (n+1)) 1).card = (free n).card := by
    apply insert_bijection
    intro a
    simp only [free,semi,cut,mem_filter,square_insert,linear_dvd 0 1 zero_ne_one]
    tauto
  rw [← he]
  exact card_filter_add_card_filter_not _

theorem square_admissible (n : ℕ) :
    (admissible (sqSet (n+2))).card = (free n).card := by
  rw [admissible_iff]
  have he : (hit (hit (sqSet (n+2)) 0) 1).card = (hit (cut (sqSet (n+1)) 1) 0).card := by
    apply insert_bijection
    intro a
    simp only [hit,cut,mem_filter,square_insert,linear_dvd 0 1 zero_ne_one]
  rw [he]
  apply insert_bijection
  intro a
  simp only [free,semi,cut,mem_filter,square_insert,linear_dvd 1 0 one_ne_zero]

theorem no_hit (b : ZMod 2) (p : Poly) (hp : p ∈ sqSet 0) : ¬linear b ∣ p := by
  obtain ⟨hm,hd⟩ := mem_monics.mp (mem_filter.mp hp).1
  intro he
  have hle := natDegree_le_of_dvd he hm.ne_zero
  rw [linear_degree,hd] at hle
  omega

def series (s : ℕ → Finset Poly) : PowerSeries ℝ :=
  PowerSeries.mk fun n => (s n).card

theorem cut_series {s : ℕ → Finset Poly} (b : ZMod 2)
    (h0 : ∀ p ∈ s 0, ¬linear b ∣ p)
    (hr : ∀ n, (cut (s n) b).card + (cut (s (n+1)) b).card = (s (n+1)).card) :
    series (fun n => cut (s n) b) = series s * geom (-1) := by
  have hinit : cut (s 0) b = s 0 := filter_true_of_mem h0
  have he : series (fun n => cut (s n) b) * (1 + PowerSeries.X) = series s := by
    apply PowerSeries.ext
    intro n
    rw [mul_add,mul_one,map_add]
    cases n with
    | zero => simp [series,PowerSeries.coeff_zero_eq_constantCoeff,hinit]
    | succ n =>
      rw [PowerSeries.coeff_succ_mul_X]
      simp only [series,PowerSeries.coeff_mk]
      rw [add_comm,← Nat.cast_add,hr n]
  have hg := geom_mul (-1)
  norm_num at hg
  rw [← he,mul_assoc,hg,mul_one]

theorem actual_series : series sqSet = squarefreeSeries := by
  apply PowerSeries.ext
  intro n
  rw [series, PowerSeries.coeff_mk]
  match n with
  | 0 => norm_num [square_small 0 (by decide),squarefreeSeries,geom,
      PowerSeries.coeff_zero_eq_constantCoeff]
  | 1 =>
    rw [square_small 1 (by decide),squarefreeSeries,sub_mul,one_mul,mul_assoc,map_sub,
      PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul']
    norm_num [geom]
  | n+2 => rw [squarefree_count,square_count]; norm_cast

theorem free_series : series free = squarefreeSeries * geom (-1)^2 := by
  have h1 : series semi = series sqSet * geom (-1) :=
    cut_series 0 (no_hit 0) remove_first
  have h2 : series free = series semi * geom (-1) :=
    cut_series 1 (fun p hp => no_hit 1 p (mem_filter.mp hp).1) remove_second
  rw [h2,h1,actual_series,mul_assoc,sq]

theorem actual_coefficient (n : ℕ) :
    ((admissible (sqSet (n+2))).card : ℝ) = PowerSeries.coeff (n+2) admissibleSeries := by
  rw [square_admissible,admissibleSeries,PowerSeries.coeff_mul_X_pow,← free_series,
    series,PowerSeries.coeff_mk]

theorem actual_rates (n : ℕ) :
    ((admissible (monics (n+2))).card : ℝ) / (monics (n+2)).card = 1/4 ∧
    ((admissible (sqSet (n+2))).card : ℝ) / (sqSet (n+2)).card = squarefreeRate n ∧
    ((admissible (monics (n+2) \ sqSet (n+2))).card : ℝ) /
      (monics (n+2) \ sqSet (n+2)).card = repeatedRate n := by
  have he : admissible (monics (n+2) \ sqSet (n+2)) =
      admissible (monics (n+2)) \ admissible (sqSet (n+2)) := by
    ext p
    simp only [admissible,mem_filter,mem_sdiff]
    tauto
  have hs : sqSet (n+2) ⊆ monics (n+2) := filter_subset _ _
  have hs' : admissible (sqSet (n+2)) ⊆ admissible (monics (n+2)) := filter_subset_filter _ hs
  rw [he,card_sdiff_of_subset hs',card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs'),
    Nat.cast_sub (card_le_card hs),actual_coefficient,binary_all,count_monics,square_count,
    repeatedRate,squarefreeRate,map_sub,map_sub,allSeries,PowerSeries.coeff_mul_X_pow,
    squarefree_count,geom,PowerSeries.coeff_mk,PowerSeries.coeff_mk]
  push_cast
  rw [pow_add]
  field_simp
  norm_num

end BinaryDensity
end AffineShiftedStrip

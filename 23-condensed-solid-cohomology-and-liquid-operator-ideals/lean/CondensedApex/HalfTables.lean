import CondensedApex.HalfBridge
import CondensedApex.LowerAsymmetric
import CondensedApex.LowerOrderFour
import CondensedApex.LowerOrderEight
import CondensedApex.LowerOrderTwelve

/-! Operator-level exclusions for the finite real boxes. -/

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
noncomputable section
namespace CondensedApex.Half
open CondensedApex.Rejection CondensedDeepExt.Mixture
open CondensedAnalytic.OperatorIdeals.Lower
open Finset

def sectionOf (n : ℕ) (T : Table) : Rows n n := fun i j => T i j

def testGram (n : ℕ) (T : Table) : Bool :=
  countAll (fun i => countAll (fun j =>
    decide ((T i j).natAbs ≤ 1) &&
    (total (fun k => T i k * T j k) n == if i = j then (n:ℤ) else 0) &&
    (total (fun k => T k i * T k j) n == if i = j then (n:ℤ) else 0)) n) n

lemma sign_of {n : ℕ} {T : Table} (hn : 0 < n) (hg : testGram n T = true) :
    Signs (sectionOf n T) := by
  unfold testGram at hg
  have h₁ (i : Fin n) := all_spec hg i.isLt
  have h (i j : Fin n) := all_spec (h₁ i) j.isLt
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,total_eq_sum] at h
  refine ⟨hn,?_,?_,?_⟩
  · intro i j
    have ht : ((T i j).natAbs:ℝ) ≤ 1 := by exact_mod_cast (h i j).1.1
    rwa [Nat.cast_natAbs,Int.cast_abs] at ht
  · intro i j
    have ht := congrArg (Int.cast (R := ℝ)) (h i j).1.2
    rw [← Fin.sum_univ_eq_sum_range] at ht
    simpa only [Int.cast_sum,Int.cast_mul,apply_ite (Int.cast (R := ℝ)),
      Int.cast_natCast,Int.cast_zero,Fin.val_inj,sectionOf,basis,mul_ite,mul_one,mul_zero] using ht
  · intro i j
    have ht := congrArg (Int.cast (R := ℝ)) (h i j).2
    rw [← Fin.sum_univ_eq_sum_range] at ht
    simpa only [Int.cast_sum,Int.cast_mul,apply_ite (Int.cast (R := ℝ)),
      Int.cast_natCast,Int.cast_zero,Fin.val_inj,sectionOf,basis,mul_ite,mul_one,mul_zero] using ht

def Excluded (n b : ℕ) (T : Table) (p q : ListN) : Prop :=
  ∀ (e : Fin n ↪ ℕ) (x y : ℕ → ℝ), box n p x → box n q y →
    quotient e (sectionOf n T) (fun i => x i) (fun i => y i) < (b:ℝ)/10^20

theorem of_box {n b : ℕ} {T : Table} {p q : ListN}
    (hh : Signs (sectionOf n T)) (hr : Reject n b T p q) :
    Excluded n b T p q := by
  intro e x y hx hy
  obtain ⟨U,V,he,hc⟩ := hr x y hx hy
  refine ratio e hh (fun i => (Nat.cast_nonneg _).trans (hx i i.isLt).1)
    (fun i => (Nat.cast_nonneg _).trans (hy i i.isLt).1)
    (fun k i : Fin n => U k i) (fun k i : Fin n => V k i) ?_ ?_
  · intro i j
    simpa only [← Fin.sum_univ_eq_sum_range,sectionOf] using he i i.isLt j j.isLt
  simp only [cost,← Fin.sum_univ_eq_sum_range] at hc
  exact hc

lemma family1 : Signs (sectionOf 4 signs1) := sign_of (by decide) (by decide +kernel)
lemma family7 : Signs (sectionOf 4 signs7) := sign_of (by decide) (by decide +kernel)
lemma family9 : Signs (sectionOf 8 signs9) := sign_of (by decide) (by decide +kernel)
lemma family15 : Signs (sectionOf 8 signs15) := sign_of (by decide) (by decide +kernel)
lemma family19 : Signs (sectionOf 8 signs19) := sign_of (by decide) (by decide +kernel)
lemma family21 : Signs (sectionOf 12 signs21) := sign_of (by decide) (by decide +kernel)

theorem exclusions :
    Excluded 4 103313168300000000000 signs1 rows1 rows1 ∧
    Excluded 4 103313168300000000000 signs1 rows3 rows3 ∧
    Excluded 4 103313168300000000000 signs1 rows4 cols4 ∧
    Excluded 4 103313168300000000000 signs1 rows5 cols5 ∧
    Excluded 4 103313168300000000000 signs1 rows6 cols6 ∧
    Excluded 4 103313168300000000000 signs7 rows1 rows1 ∧
    Excluded 4 103313168300000000000 signs7 rows1 cols8 ∧
    Excluded 8 102930000000000000000 signs9 rows9 rows9 ∧
    Excluded 8 102930000000000000000 signs9 rows10 rows10 ∧
    Excluded 8 102930000000000000000 signs9 rows11 cols11 ∧
    Excluded 8 102930000000000000000 signs9 rows12 cols12 ∧
    Excluded 8 102930000000000000000 signs9 rows13 cols13 ∧
    Excluded 8 102930000000000000000 signs9 rows14 cols14 ∧
    Excluded 8 102930000000000000000 signs15 rows15 cols15 ∧
    Excluded 8 102930000000000000000 signs15 rows16 cols16 ∧
    Excluded 8 102930000000000000000 signs15 rows17 cols17 ∧
    Excluded 8 102930000000000000000 signs15 rows18 cols18 ∧
    Excluded 8 102930000000000000000 signs19 rows19 cols19 ∧
    Excluded 8 102930000000000000000 signs19 rows20 cols20 ∧
    Excluded 12 103100000000000000000 signs21 rows21 rows21 ∧
    Excluded 12 103100000000000000000 signs21 rows21 cols22 ∧
    Excluded 12 103100000000000000000 signs21 rows23 rows23 ∧
    Excluded 12 103100000000000000000 signs21 rows23 cols24 ∧
    Excluded 12 103100000000000000000 signs21 rows25 cols25 :=
  ⟨of_box family1 reject1,
   of_box family1 reject3,
   of_box family1 reject4,
   of_box family1 reject5,
   of_box family1 reject6,
   of_box family7 reject7,
   of_box family7 reject8,
   of_box family9 reject9,
   of_box family9 reject10,
   of_box family9 reject11,
   of_box family9 reject12,
   of_box family9 reject13,
   of_box family9 reject14,
   of_box family15 reject15,
   of_box family15 reject16,
   of_box family15 reject17,
   of_box family15 reject18,
   of_box family19 reject19,
   of_box family19 reject20,
   of_box family21 reject21,
   of_box family21 reject22,
   of_box family21 reject23,
   of_box family21 reject24,
   of_box family21 reject25⟩

end CondensedApex.Half

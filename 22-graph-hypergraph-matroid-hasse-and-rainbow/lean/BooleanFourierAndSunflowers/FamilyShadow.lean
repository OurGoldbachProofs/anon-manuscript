module
public import Mathlib.RingTheory.Binomial
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SetFamily.KruskalKatona
public import Mathlib.Combinatorics.SetFamily.Compression.Down
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BooleanFourierAndSunflowers.Family
open Finset
open scoped FinsetFamily

variable {α : Type*} [DecidableEq α] {A : Finset (Finset α)} {k : ℕ}

/-- Incidences counted by points and by members. -/
theorem sumLinks [Fintype α] (hu : (A : Set (Finset α)).Sized k) :
    ∑ i, (#(A.memberSubfamily i) : ℝ) = (#A : ℝ) * k := by
  have e (i : α) : (#(A.memberSubfamily i) : ℝ) = ∑ s ∈ A, if i ∈ s then (1 : ℝ) else 0 := by
    rw [sum_boole, memberSubfamily, card_image_of_injOn]
    apply (erase_injOn' i).mono
    simp
  simp_rw [e]
  rw [sum_comm]
  calc
    _ = ∑ _s ∈ A, (k : ℝ) := by
      refine sum_congr rfl fun s hs => ?_
      rw [sum_boole, filter_mem_eq_inter, univ_inter, hu hs]
    _ = _ := by simp

theorem linkSize (hu : (A : Set (Finset α)).Sized (k+1)) (i : α) :
    (A.memberSubfamily i : Set (Finset α)).Sized k := by
  intro s hs
  obtain ⟨h, h'⟩ := mem_memberSubfamily.mp hs
  have he := hu h
  rw [card_insert_of_notMem h'] at he
  exact Nat.succ.inj he

theorem linkInside (A : Finset (Finset α)) (i : α) :
    A.memberSubfamily i ⊆ (∂ A).nonMemberSubfamily i := by
  intro s hs
  obtain ⟨h, h'⟩ := mem_memberSubfamily.mp hs
  exact mem_nonMemberSubfamily.mpr ⟨mem_shadow_iff_insert_mem.mpr ⟨i, h', h⟩, h'⟩

theorem shadowLink (A : Finset (Finset α)) (i : α) :
    ∂ (A.memberSubfamily i) ⊆ (∂ A).memberSubfamily i := by
  intro s hs
  obtain ⟨a, ha, hu⟩ := mem_shadow_iff_insert_mem.mp hs
  obtain ⟨h, h'⟩ := mem_memberSubfamily.mp hu
  simp only [mem_insert, not_or] at h'
  rw [insert_comm] at h
  exact mem_memberSubfamily.mpr ⟨mem_shadow_iff_insert_mem.mpr
    ⟨a, by simp [ha, Ne.symm h'.1], h⟩, h'.2⟩

theorem binomialStep (x : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * Ring.choose x (k+1) = Ring.choose x k * (x-k) := by
  simpa only [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    show k.succ - k = 1 by omega, Ring.choose_one_right] using
    Ring.choose_smul_choose x (Nat.le_succ k)

/-- A form with no rounding. Below the threshold shadow, all links satisfy
the linear bound. Summing them gives that same bound one rank higher. -/
theorem shadowDichotomy [Fintype α] (A : Finset (Finset α)) (k : ℕ) (x : ℝ)
    (hx : (k : ℝ) < x) (hu : (A : Set (Finset α)).Sized (k+1)) :
    Ring.choose x k ≤ (#(∂ A) : ℝ) ∨
    ((k : ℝ) + 1) * #A ≤ (#(∂ A) : ℝ) * (x-k) := by
  induction k generalizing A x with
  | zero =>
    rcases A.eq_empty_or_nonempty with hz | ⟨s, hs⟩
    · right; simp [hz]
    have hp : 0 < #s := by rw [hu hs]; decide
    obtain ⟨i, hi⟩ := card_pos.mp hp
    left
    rw [Ring.choose_zero_right]
    exact_mod_cast (card_pos.mpr ⟨_, erase_mem_shadow hs hi⟩ : 0 < #(∂ A))
  | succ k ih =>
    refine or_iff_not_imp_left.mpr fun hsmall => ?_
    push Not at hsmall
    have hx' : (k : ℝ) < x - 1 := by push_cast at hx; linarith
    have eq : x - (k.succ : ℝ) = x - 1 - (k : ℝ) := by push_cast; ring
    have step (i : α) : ((k : ℝ) + 1) * #(A.memberSubfamily i) ≤
        (#((∂ A).memberSubfamily i) : ℝ) * (x - 1 - (k : ℝ)) := by
      apply le_trans _ (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (card_le_card (shadowLink A i))) (sub_nonneg.mpr hx'.le))
      rcases ih (A.memberSubfamily i) (x - 1) hx' (linkSize hu i) with h | h
      · have he := Ring.choose_succ_succ (x - 1) k
        rw [sub_add_cancel] at he
        have hc : (#(A.memberSubfamily i) : ℝ) + #(∂ (A.memberSubfamily i)) ≤ #(∂ A) := by
          exact_mod_cast ((add_le_add (card_le_card (linkInside A i))
            (card_le_card (shadowLink A i))).trans (by
              rw [add_comm, card_memberSubfamily_add_card_nonMemberSubfamily]))
        have hL : (#(A.memberSubfamily i) : ℝ) ≤ Ring.choose (x - 1) (k+1) := by
          linarith only [hc, he, h, hsmall]
        refine (mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ k+1)).trans ?_
        rw [binomialStep]
        exact mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hx'.le)
      · exact h
    have hsum := sum_le_sum (s := univ) (fun i _ => step i)
    rw [← mul_sum, ← sum_mul, sumLinks hu, sumLinks hu.shadow, Nat.succ_sub_one] at hsum
    rw [eq]
    apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < k + 1 by positivity)).mp
    push_cast at hsum ⊢
    linarith only [hsum]

theorem fractionalKruskalKatona [Fintype α] {x : ℝ}
    (hu : (A : Set (Finset α)).Sized (k+1)) (hx : (k : ℝ) < x)
    (hc : Ring.choose x (k+1) ≤ (#A : ℝ)) : Ring.choose x k ≤ (#(∂ A) : ℝ) := by
  rcases shadowDichotomy A k x hx hu with h | h
  · exact h
  apply (mul_le_mul_iff_left₀ (sub_pos.mpr hx)).mp
  rw [← binomialStep]
  exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans h

theorem colexSharp {n : ℕ} {F C : Finset (Finset (Fin n))} (i : ℕ)
    (hu : (F : Set (Finset (Fin n))).Sized k) (h : #C ≤ #F)
    (hc : Finset.Colex.IsInitSeg C k) : #(∂^[i] C) ≤ #(∂^[i] F) :=
  Finset.iterated_kk hu h hc

end BooleanFourierAndSunflowers.Family

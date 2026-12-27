module
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Finset.Sym
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Positivity

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BooleanFourierAndSunflowers.Growth
open Finset
open scoped Pointwise

/-- The first n positive integers. -/
def ap (n : ℕ) : Finset ℕ := Icc 1 n

/-- The first n powers of two, starting at one. -/
def gp (n : ℕ) : Finset ℕ := (range n).image (2 ^ ·)

@[simp] theorem card_ap (n : ℕ) : #(ap n) = n := by simp [ap]

@[simp] theorem card_gp (n : ℕ) : #(gp n) = n := by
  rw [gp, card_image_of_injective _ (Nat.pow_right_injective (by decide : 2 ≤ 2)), card_range]

theorem ap_sum (n : ℕ) : #(ap n + ap n) = 2 * n - 1 := by
  have h : ap n + ap n = Icc 2 (2 * n) := by
    ext x
    simp only [ap, mem_add, mem_Icc]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      omega
    · intro hx
      exact ⟨x / 2, by omega, x - x / 2, by omega, by omega⟩
  rw [h, Nat.card_Icc]
  omega

theorem gp_product (n : ℕ) : #(gp n * gp n) = 2 * n - 1 := by
  have h : gp n * gp n = gp (2 * n - 1) := by
    ext x
    simp only [gp, mem_mul, mem_image, mem_range]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, by omega, pow_add 2 a b⟩
    · rintro ⟨a, ha, rfl⟩
      refine ⟨_, ⟨a / 2, by omega, rfl⟩, _, ⟨a - a / 2, by omega, rfl⟩, ?_⟩
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
  rw [h, card_gp]

theorem powers_lex {a b c d : ℕ} (ha : a ≤ b) (h : b < d) :
    2 ^ a + 2 ^ b < 2 ^ c + 2 ^ d := by
  have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) (show b + 1 ≤ d from h)
  rw [pow_succ] at h2
  have : 0 < 2 ^ c := by positivity
  omega

theorem ordered_powers {a b c d : ℕ} (ha : a ≤ b) (hc : c ≤ d)
    (h : 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d) : s(a,b) = s(c,d) := by
  obtain hbd | rfl | hdb := lt_trichotomy b d
  · exact ((powers_lex ha hbd).ne h).elim
  · rw [Nat.pow_right_injective (by decide : 2 ≤ 2) (Nat.add_right_cancel h)]
  · exact ((powers_lex hc hdb).ne h.symm).elim

def pairSum : Sym2 ℕ → ℕ := Sym2.lift ⟨fun i j => 2 ^ i + 2 ^ j, fun _ _ => add_comm _ _⟩

theorem pairSum_injective : Function.Injective pairSum := by
  intro x y
  induction x using Sym2.inductionOn with
  | _ a b =>
    induction y using Sym2.inductionOn with
    | _ c d =>
      change 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d → s(a,b) = s(c,d)
      intro h
      rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
      · exact ordered_powers hab hcd h
      · exact (ordered_powers hab hdc (h.trans (add_comm _ _))).trans Sym2.eq_swap
      · exact Sym2.eq_swap.trans (ordered_powers hba hcd ((add_comm _ _).trans h))
      · exact Sym2.eq_swap.trans ((ordered_powers hba hdc
          ((add_comm _ _).trans (h.trans (add_comm _ _)))).trans Sym2.eq_swap)

theorem gp_sum (n : ℕ) : #(gp n + gp n) = n * (n + 1) / 2 := by
  have h : gp n + gp n = (range n).sym2.image pairSum := by
    ext x
    constructor
    · intro hx
      obtain ⟨_, ha, _, hb, rfl⟩ := mem_add.mp hx
      obtain ⟨a, haa, rfl⟩ := mem_image.mp ha
      obtain ⟨b, hbb, rfl⟩ := mem_image.mp hb
      exact mem_image.mpr ⟨s(a,b), mk_mem_sym2_iff.mpr ⟨haa, hbb⟩, rfl⟩
    · intro hx
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
      induction p using Sym2.inductionOn with
      | _ a b =>
        obtain ⟨ha, hb⟩ := mk_mem_sym2_iff.mp hp
        exact add_mem_add (mem_image_of_mem (2 ^ ·) ha) (mem_image_of_mem (2 ^ ·) hb)
  rw [h, card_image_of_injective _ pairSum_injective, card_sym2, card_range, Nat.choose_two_right,
    Nat.add_sub_cancel, Nat.mul_comm]

end BooleanFourierAndSunflowers.Growth

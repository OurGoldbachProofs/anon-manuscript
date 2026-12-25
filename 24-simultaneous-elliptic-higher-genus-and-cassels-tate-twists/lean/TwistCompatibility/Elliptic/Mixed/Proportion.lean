import TwistCompatibility.Elliptic.Mixed.Section

noncomputable section
namespace TwistCompatibility.Elliptic.Mixed

open Module LinearMap Submodule Finset
open scoped Classical

/-- The parity bit w is 0 for positive root number and 1 for negative. -/
def proportion (b d w r : ℕ) (split : Bool) (oldNegative : Prop) : ℚ :=
  if w ≠ r then 0 else
  if b ≤ r then 1 else
  if split = false ∨ r+2 ≤ b then 0 else
  if oldNegative then 1 else 1 - (2^d : ℚ)⁻¹

theorem positive_half (b d w r : ℕ) (split : Bool) (neg : Prop) :
    proportion b d w r split neg = 0 ∨ 1/2 ≤ proportion b d w r split neg := by
  unfold proportion
  split_ifs <;> first | exact Or.inl rfl | norm_num
  cases d with
  | zero => norm_num
  | succ n =>
    have h : (2:ℚ) ≤ 2^(n+1) := by
      rw [pow_succ]
      have h : (1:ℚ) ≤ 2^n := one_le_pow₀ (by norm_num)
      linarith
    have e := one_div_le_one_div_of_le (show (0:ℚ) < 2 by norm_num) h
    rw [one_div (2^(n+1) : ℚ)] at e
    right
    linarith

/-- Test after removing the single global torsion direction. In the inert
case every character is ignored, so repeated samples have equal weight. -/
def pass (b w r : ℕ) (split : Bool) (negative : Prop) : Prop :=
  w = r ∧ (b ≤ r ∨ (split = true ∧ b = r+1 ∧ negative))

variable {U P : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup P] [Module F P] [FiniteDimensional F P]
    {B S : Submodule F U} {split : Bool}

theorem test_equivalence (L : Localization B S P split) (φ : Dual F B)
    (hφ : split = true → (ell L = 0 ↔ φ = 0))
    {r w : ℕ} (hr : r ≤ 1) (hw : s S % 2 = w) :
    s S = r ↔ pass (finrank F B) w r split (φ ≠ 0) := by
  rw [success_iff L hr hw,pass]
  have a := (dimension L).2.2.1
  apply and_congr_right
  intro _
  cases split with
  | false => simp only [Bool.toNat_false] at a; simp; omega
  | true =>
    have hφ' := hφ rfl
    simp only [Bool.toNat_true] at a
    simp only [true_and, ne_eq, ← hφ']
    omega

variable {V : Type} [AddCommGroup V] [Module F V] {B₀ C : Submodule F V}
    (hc : IsCompl B₀ C) (ρ : Dual F B₀)

def fraction {ι : Type} [Fintype ι] (p : ι → Prop) : ℚ :=
  (Fintype.card ι : ℚ)⁻¹ * ∑ i, if p i then 1 else 0

theorem constant_fraction {ι : Type} [Fintype ι] [Nonempty ι] (p : ι → Prop) (a : Prop)
    (he : ∀ i, p i ↔ a) : fraction p = if a then 1 else 0 := by
  unfold fraction
  by_cases ha : a
  · simp [he,ha]
  simp [he,ha]

theorem negative_fraction [FiniteDimensional F V] [Fintype (Dual F C)] :
    fraction (fun ψ => extend hc ρ ψ ≠ 0) =
      if ρ ≠ 0 then 1 else 1 - (2^h B₀ : ℚ)⁻¹ := by
  by_cases hh : ρ = 0
  · subst ρ
    simp only [ne_eq, not_true_eq_false, ite_false, fraction, extend_zero, true_and]
    have aux (ψ : Dual F C) :
        (if ¬ ψ = 0 then (1:ℚ) else 0) = 1 - (if ψ = 0 then 1 else 0) := by
      split_ifs <;> simp_all
    simp_rw [aux]
    rw [sum_sub_distrib,Fintype.sum_ite_eq',sum_const,card_univ,nsmul_eq_mul,mul_one,
      dual_count hc,Nat.cast_pow,Nat.cast_ofNat,mul_sub,mul_one,inv_mul_cancel₀ (by positivity)]
  rw [ite_eq_left hh,constant_fraction _ True (by simp [extend_zero,hh]), ite_eq_left trivial]

theorem exact_proportion [FiniteDimensional F V] [Fintype (Dual F C)] (w r : ℕ) (split : Bool) :
    fraction (fun ψ => pass (finrank F V) w r split (extend hc ρ ψ ≠ 0)) =
      proportion (finrank F V) (h B₀) w r split (ρ ≠ 0) := by
  unfold proportion
  split
  · rename_i hw
    rw [constant_fraction _ False (by simp [pass,hw]),ite_eq_right not_false]
  split
  · rename_i hw hb
    rw [constant_fraction _ True (by simp [pass,not_ne_iff.mp hw,hb]),ite_eq_left trivial]
  split
  · rename_i hw hb hs
    rw [constant_fraction _ False ?_,ite_eq_right not_false]
    rcases hs with hs|hs
    · simp [pass,hb,hs]
    · simp [pass,hb,show finrank F V ≠ r+1 by omega]
  rename_i hw hb hs
  have ht : split = true := by cases split <;> simp_all
  have hd : finrank F V = r+1 := by omega
  simp only [pass,not_ne_iff.mp hw,Nat.not_succ_le_self,ht,hd,true_and,false_or]
  rw [negative_fraction hc ρ]
  split_ifs <;> rfl

/-- Average of the joint indicator on the fiber of a fixed old class. -/
theorem joint [FiniteDimensional F V] [Fintype (Dual F C)]
    (s₁ r₁ w r : ℕ) (split : Bool) :
    fraction (fun ψ => s₁ = r₁ ∧ pass (finrank F V) w r split (extend hc ρ ψ ≠ 0)) =
      (if s₁ = r₁ then 1 else 0) * proportion (finrank F V) (h B₀) w r split (ρ ≠ 0) := by
  by_cases h₁ : s₁ = r₁
  · simp only [h₁,true_and,ite_true,one_mul,exact_proportion]
  rw [constant_fraction _ False (by simp [h₁]),ite_eq_right not_false,ite_eq_right h₁,zero_mul]

end TwistCompatibility.Elliptic.Mixed

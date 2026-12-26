import OddPrimeSelmerLifting.Wild
import OddPrimeSelmerLifting.Descent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddPrimeSelmerLifting

namespace Family

/-- The splitting and quadratic nonresidue tests for primes away from six. -/
def silent (p : ℕ) : Prop :=
  p % 3 = 1 ∧ (p % 8 = 3 ∨ p % 8 = 5)

theorem residue_silent {p : ℕ}
    (h : p ≡ 19 [MOD 72] ∨ p ≡ 13 [MOD 72] ∨ p ≡ 37 [MOD 72]) :
    silent p := by
  unfold silent
  unfold Nat.ModEq at h
  omega

theorem cube_at_three (S : Finset ℕ) (h : ∀ q ∈ S, q ≡ 19 [MOD 72]) :
    (∏ q ∈ S, q) ≡ 1 [MOD 9] := by
  refine Finset.prod_induction (fun q : ℕ => q) (fun n => n ≡ 1 [MOD 9]) ?_ rfl ?_
  · intro a b ha hb
    exact ha.mul hb
  · intro q hq
    have e := Nat.ModEq.of_dvd (by decide : 9 ∣ 72) (h q hq)
    exact e.trans (by decide : 19 ≡ 1 [MOD 9])

def wildUnit (S : Finset ℕ) (p : ℕ) := 2 * ((∏ q ∈ S, q) * p)^2 % 9

theorem two_classes (S : Finset ℕ) (h : ∀ q ∈ S, q ≡ 19 [MOD 72]) {p : ℕ}
    (hp : p ≡ 13 [MOD 72] ∨ p ≡ 37 [MOD 72]) :
    (∀ q ∈ S, silent q) ∧ silent p ∧
    (p ≡ 13 [MOD 72] → wildUnit S p = 5) ∧
    (p ≡ 37 [MOD 72] → wildUnit S p = 2) := by
  refine ⟨fun q hq => residue_silent (.inl (h q hq)), residue_silent (.inr hp), ?_, ?_⟩
  · intro e
    exact Nat.ModEq.mul (Nat.ModEq.refl 2) (Nat.ModEq.pow 2 ((cube_at_three S h).mul
      (Nat.ModEq.of_dvd (by decide : 9 ∣ 72) e)))
  · intro e
    exact Nat.ModEq.mul (Nat.ModEq.refl 2) (Nat.ModEq.pow 2 ((cube_at_three S h).mul
      (Nat.ModEq.of_dvd (by decide : 9 ∣ 72) e)))

/-- The nontrivial unit class over the unramified quadratic algebra at three. -/
theorem unit_test : (1:ℕ)^8 + 28*2 + 70*4 + 28*8 + 16 ≡ 1 [MOD 9] ∧
    8+56*2+56*4+8*8 ≡ 3 [MOD 9] := by decide

/-- Arithmetic inputs: the one unit column is nonzero at three,
all other local conditions are automatic, and the component ratio
has the indicated local contribution. -/
def UnitColumn (u a b : ℕ) : Prop :=
  ∃ z : F, z ≠ 0 ∧
    (3:ℕ)^b = (Finset.univ.filter (fun x : F =>
      Wild.phiCode 0 u = 0 ∨ x*z = 0)).card ∧
    (a:ℤ) - b = -1 + (Wild.phiCode 0 u : ℤ)

theorem column_sizes {a b : ℕ} :
    (UnitColumn 5 a b → a = 0 ∧ b = 0) ∧
    (UnitColumn 2 a b → a = 0 ∧ b = 1) := by
  have mono := (pow_right_strictMono₀ (by decide : (1:ℕ) < 3)).injective
  constructor
  · rintro ⟨z,hz,h,e⟩
    simp [Wild.phiCode,mul_eq_zero,hz] at h e
    have hc : (Finset.univ.filter (fun x : F => x = 0)).card = 1 := by decide
    rw [hc] at h
    have hb : b = 0 := mono h
    omega
  · rintro ⟨z,hz,h,e⟩
    simp [Wild.phiCode,ZMod.card] at h e
    have hb : b = 1 := mono (by simpa using h)
    omega

theorem uniform_pair (S : Finset ℕ) (h : ∀ q ∈ S, q ≡ 19 [MOD 72]) {p : ℕ}
    (hp : p ≡ 13 [MOD 72] ∨ p ≡ 37 [MOD 72])
    {a b full : ℕ} (column : UnitColumn (wildUnit S p) a b)
    (ct : CasselsTate a b 0 0 0 full) :
    a = 0 ∧ full = b ∧
      (p ≡ 13 [MOD 72] → b = 0) ∧ (p ≡ 37 [MOD 72] → b = 1) := by
  obtain ⟨_,_,he,ho⟩ := two_classes S h hp
  rcases hp with e | e
  · rw [he e] at column
    obtain ⟨ha,hb⟩ := column_sizes.1 column
    have := full_small ct (by omega)
    unfold Nat.ModEq at *
    omega
  · rw [ho e] at column
    obtain ⟨ha,hb⟩ := column_sizes.2 column
    have := full_small ct (by omega)
    unfold Nat.ModEq at *
    omega

end Family

end OddPrimeSelmerLifting

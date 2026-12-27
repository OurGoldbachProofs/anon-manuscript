import UniformFaltingsCHMAndHigherRankChabauty.UfcQuotients
import UniformFaltingsCHMAndHigherRankChabauty.UfcMordell
import UniformFaltingsCHMAndHigherRankChabauty.UfcSixteen

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ufc

open Polynomial
noncomputable section

def simple (d : ℚ) := evenSix 1 0 0 d

theorem purePower (d : ℚ) : simple d = X^6 - C (-d) := by
  simp [simple, evenSix, cubic]
  ring

theorem simpleSmooth {d : ℚ} (hd : d ≠ 0) : SmoothSix (simple d) := by
  rw [purePower]
  refine ⟨natDegree_X_pow_sub_C _, discriminant (by rw [natDegree_X_pow_sub_C]; decide)
    (separable_X_pow_sub_C _ (by norm_num) (neg_ne_zero.mpr hd))⟩

theorem simpleInfinity (d y : ℚ) : On (simple d) (none,y) ↔ y = 1 ∨ y = -1 :=
  infinity_pair (by rw [simple, evenTop,one_pow]) y

theorem simpleAffine (x y d : ℚ) : On (simple d) (some x,y) ↔ y^2 = (x^2)^3 + d := by
  simp [On, simple, evenSix, cubic]

def exactPoints (f : ℚ[X]) (S : Finset Chart) (n : ℕ) : Prop :=
  SmoothSix f ∧ S.card = n ∧ ∀ P, On f P ↔ P ∈ S

def four (b : ℚ) : Finset Chart := {(none,1),(none,-1),(some 0,b),(some 0,-b)}
def branched (b : ℚ) : Finset Chart := {(none,1),(none,-1),(some b,0),(some (-b),0)}

theorem twoNotSquare (x : ℚ) : x^2 ≠ 2 := by
  intro h
  have he : IsSquare ((2 : ℕ) : ℚ) := ⟨x, by simpa [sq] using h.symm⟩
  obtain ⟨n,hn⟩ := Rat.isSquare_natCast_iff.mp he
  have ht := congrArg Nat.sqrt hn
  rw [Nat.sqrt_eq] at ht
  rw [← ht] at hn
  norm_num at hn

theorem sixRational :
    ∃ S : Finset EChart, S.card = 6 ∧ ∀ P, P ∈ elliptic (cubic 1 0 0 1) ↔ P ∈ S := by
  refine ⟨{none, some (-1,0), some (0,1), some (0,-1), some (2,3), some (2,-3)},
    by decide, ?_⟩
  rintro (_|⟨x,y⟩)
  · simp [elliptic]
  · simp [elliptic,cubic,mordellOne]
    tauto

theorem twoRational :
    ∃ S : Finset EChart, S.card = 2 ∧ ∀ P, P ∈ elliptic (cubic 1 0 0 (-1)) ↔ P ∈ S := by
  refine ⟨{none, some (1,0)},by decide,?_⟩
  rintro (_|⟨x,y⟩)
  · simp [elliptic]
  · simp [elliptic,cubic,← sub_eq_add_neg,mordellMinusOne]

theorem threeRational :
    ∃ S : Finset EChart, S.card = 3 ∧ ∀ P, P ∈ elliptic (cubic 1 0 0 16) ↔ P ∈ S := by
  refine ⟨{none,some (0,4),some (0,-4)},by decide,?_⟩
  rintro (_|⟨x,y⟩)
  · simp [elliptic]
  · simp [elliptic,cubic,mordellSixteen]
    tauto

theorem plusOne : exactPoints (simple 1) (four 1) 4 := by
  refine ⟨simpleSmooth one_ne_zero, by decide, ?_⟩
  rintro ⟨_|x,y⟩
  · simp [four,simpleInfinity]
  · have hn : x^2 ≠ -1 := by nlinarith
    simp [four,simpleAffine,mordellOne,hn,twoNotSquare]
    tauto

theorem minusOne : exactPoints (simple (-1)) (branched 1) 4 := by
  refine ⟨simpleSmooth (by norm_num), by decide, ?_⟩
  rintro ⟨_|x,y⟩
  · simp [branched,simpleInfinity]
  · have he : x^2 = 1 ↔ x = 1 ∨ x = -1 := by
      simp
    simp [branched,simpleAffine,← sub_eq_add_neg,mordellMinusOne,he]
    tauto

theorem plusSixteen : exactPoints (simple 16) (four 4) 4 := by
  refine ⟨simpleSmooth (by norm_num), by decide, ?_⟩
  rintro ⟨_|x,y⟩
  · simp [four,simpleInfinity]
  · simp [four,simpleAffine,mordellSixteen]
    tauto

def shift (k : ℚ) := evenSix 1 (3*k) (3*k^2) (k^3-1)

theorem shiftSmooth {k : ℚ} (h : k^3 ≠ 1) : SmoothSix (shift k) := by
  apply smoothQuotient one_ne_zero (sub_ne_zero.mpr h)
  refine ⟨-1, C (1/3 : ℚ) * (X + C k), ?_⟩
  simp [cubic,derivative_mul, derivative_pow, map_ofNat]
  have hi : C (3 : ℚ)⁻¹ * 3 = 1 := by
    rw [show (3 : ℚ[X]) = C 3 by simp [map_ofNat], ← map_mul]
    norm_num
  linear_combination (X^3 + 3*C k*X^2 + 3*C k^2*X + C k^3) * hi

theorem shiftAffine (x y k : ℚ) :
    On (shift k) (some x,y) ↔ x^2 + k = 1 ∧ y = 0 := by
  rw [← mordellMinusOne]
  simp [On,shift,evenSix,cubic]
  ring_nf

theorem infiniteModels : Function.Injective shift := by
  intro k l h
  have hh := congrArg (fun f : ℚ[X] => f.eval 0) h
  simp [shift, evenSix, cubic] at hh
  exact (show Odd 3 by decide).pow_injective (by linarith)

theorem family {b : ℚ} (hb : b ≠ 0) : exactPoints (shift (1-b^2)) (branched b) 4 := by
  have hk : (1-b^2)^3 ≠ 1 := by
    intro h
    have he := (show Odd 3 by decide).pow_injective (show (1-b^2)^3 = 1^3 by simpa)
    exact hb (by nlinarith)
  refine ⟨shiftSmooth hk, ?_, ?_⟩
  · have ht : b ≠ -b := by intro h; apply hb; linarith
    unfold branched
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    all_goals norm_num [ht]
  · rintro ⟨_|x,y⟩
    · have hi : (shift (1-b^2)).coeff 6 = 1^2 := by rw [shift,evenTop,one_pow]
      rw [infinity_pair hi]
      simp [branched]
    · have he : x^2 + (1-b^2) = 1 ↔ x^2 = b^2 := by constructor <;> intro h <;> linarith
      simp [shiftAffine, he,sq_eq_sq_iff_eq_or_eq_neg,branched]
      tauto

end

end Ufc

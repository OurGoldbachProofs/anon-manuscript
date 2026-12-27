module

public import QuarticAndSexticTwistsMordell.QstCensusMasks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

theorem censusShift {x y k : ℤ} {C : ℕ} (hk : k + 8 = C)
    (h : y ^ 2 = x ^ 3 + k) (hl : 2 ≤ x) :
    y.natAbs ^ 2 = censusCubic C (x - 2).toNat := by
  apply Int.ofNat_inj.mp
  unfold censusCubic
  push_cast
  rw [sq_abs, h, Int.toNat_of_nonneg (by omega), ← hk]
  ring

theorem censusLower {x y k : ℤ} (hk : k ≤ 24) (h : y ^ 2 = x ^ 3 + k) : -2 ≤ x := by
  by_contra! hlt
  have hh := (show Odd 3 by decide).pow_le_pow.mpr (show x ≤ -3 by omega)
  nlinarith [sq_nonneg y]

theorem censusNoSquare {x y k : ℤ} (h : y ^ 2 = x ^ 3 + k) (b : ℤ)
    (hb : b ^ 2 < x ^ 3 + k ∧ x ^ 3 + k < (b + 1) ^ 2) : False := by
  have hy : (y ≤ b ∨ y ≥ b + 1) ∧ (-y ≤ b ∨ -y ≥ b + 1) := by omega
  rcases hy with ⟨h₁ | h₁, h₂ | h₂⟩
  · nlinarith [mul_nonneg (show 0 ≤ b - y by omega) (show 0 ≤ b + y by omega)]
  all_goals nlinarith

theorem censusSignMember {S : Finset (ℤ × ℤ)} {x y k : ℤ}
    (h : y ^ 2 = x ^ 3 + k) (b : ℤ) (hb : x ^ 3 + k = b ^ 2)
    (hp : (x, b) ∈ S) (hn : (x, -b) ∈ S) : (x, y) ∈ S := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans hb) with rfl | rfl <;> assumption

def censusSeventeen : Finset (ℤ × ℤ) :=
  {(-2, 3), (-2, -3), (-1, 4), (-1, -4), (2, 5), (2, -5), (4, 9), (4, -9),
   (8, 23), (8, -23), (43, 282), (43, -282), (52, 375), (52, -375),
   (5234, 378661), (5234, -378661)}

def censusTwentyFour : Finset (ℤ × ℤ) :=
  {(-2, 4), (-2, -4), (1, 5), (1, -5), (10, 32), (10, -32),
   (8158, 736844), (8158, -736844)}

def censusMinusSeven : Finset (ℤ × ℤ) :=
  {(2, 1), (2, -1), (32, 181), (32, -181)}

theorem censusSignedCounts :
    censusSeventeen.card = 16 ∧ (censusSeventeen.filter (fun P => 0 < P.2)).card = 8 ∧
    censusTwentyFour.card = 8 ∧ (censusTwentyFour.filter (fun P => 0 < P.2)).card = 4 ∧
    censusMinusSeven.card = 4 ∧ (censusMinusSeven.filter (fun P => 0 < P.2)).card = 2 := by
  decide +kernel

theorem censusValid :
    (∀ P ∈ censusSeventeen, P.2 ^ 2 = P.1 ^ 3 + 17) ∧
    (∀ P ∈ censusTwentyFour, P.2 ^ 2 = P.1 ^ 3 + 24) ∧
    (∀ P ∈ censusMinusSeven, P.2 ^ 2 = P.1 ^ 3 + (-7)) := by
  decide +kernel

/-- This is a census in x. There is no cutoff on y. -/
theorem censusSeventeenIff {x y : ℤ} (hx : x ≤ 8192) :
    y ^ 2 = x ^ 3 + 17 ↔ (x, y) ∈ censusSeventeen := by
  refine ⟨fun h => ?_, censusValid.1 (x, y)⟩
  have hc : x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 8 ∨
      x = 43 ∨ x = 52 ∨ x = 5234 := by
    by_cases hl : 2 ≤ x
    · have hc := censusCandidatesSeventeen (n := (x - 2).toNat) (by omega)
        (censusShift (by decide) h hl)
      omega
    have := censusLower (by decide) h
    omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact censusSignMember h 3 (by decide) (by decide +kernel) (by decide +kernel)
  · exact censusSignMember h 4 (by decide) (by decide +kernel) (by decide +kernel)
  · exact (censusNoSquare h 4 (by decide)).elim
  · exact (censusNoSquare h 4 (by decide)).elim
  · exact censusSignMember h 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact censusSignMember h 9 (by decide) (by decide +kernel) (by decide +kernel)
  · exact censusSignMember h 23 (by decide) (by decide +kernel) (by decide +kernel)
  · exact censusSignMember h 282 (by decide) (by decide +kernel) (by decide +kernel)
  · exact censusSignMember h 375 (by decide) (by decide +kernel) (by decide +kernel)
  · exact censusSignMember h 378661 (by decide) (by decide +kernel) (by decide +kernel)

theorem censusTwentyFourIff {x y : ℤ} (hx : x ≤ 8192) :
    y ^ 2 = x ^ 3 + 24 ↔ (x, y) ∈ censusTwentyFour := by
  refine ⟨fun h => ?_, censusValid.2.1 (x, y)⟩
  have hc : x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 10 ∨ x = 8158 := by
    by_cases hl : 2 ≤ x
    · have hc := censusCandidatesTwentyFour (n := (x - 2).toNat) (by omega)
        (censusShift (by decide) h hl)
      omega
    have := censusLower (by decide) h
    omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact censusSignMember h 4 (by decide) (by decide +kernel) (by decide +kernel)
  · exact (censusNoSquare h 4 (by decide)).elim
  · exact (censusNoSquare h 4 (by decide)).elim
  · exact censusSignMember h 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact censusSignMember h 32 (by decide) (by decide +kernel) (by decide +kernel)
  · exact censusSignMember h 736844 (by decide) (by decide +kernel) (by decide +kernel)

theorem censusMinusSevenIff {x y : ℤ} (hx : x ≤ 8192) :
    y ^ 2 = x ^ 3 + (-7) ↔ (x, y) ∈ censusMinusSeven := by
  refine ⟨fun h => ?_, censusValid.2.2 (x, y)⟩
  have hl : 2 ≤ x := by
    by_contra! hlt
    have hh := (show Odd 3 by decide).pow_le_pow.mpr (show x ≤ 1 by omega)
    nlinarith [sq_nonneg y]
  have hc := censusCandidatesMinusSeven (n := (x - 2).toNat) (by omega)
    (censusShift (by decide) h hl)
  rcases (show x = 2 ∨ x = 32 by omega) with rfl | rfl
  · exact censusSignMember h 1 (by decide) (by decide +kernel) (by decide +kernel)
  · exact censusSignMember h 181 (by decide) (by decide +kernel) (by decide +kernel)

end QuarticAndSexticTwistsMordell


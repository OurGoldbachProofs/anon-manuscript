import OddPrimeSelmerLifting.Reciprocity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddPrimeSelmerLifting

variable {a b c d i j x y : ℕ}

/-- The unavoidable total dimension for a single new place. -/
def excess (a b : ℕ) := (a - 1) + (b - 1)

theorem obligatory (h : Change i j x y a b c d) (hi : i ≤ 1) (hj : j ≤ 1) :
    a - 1 ≤ c ∧ b - 1 ≤ d := by
  obtain ⟨_, _, _, _, u, v, hu, hv, -, -, -⟩ := h
  omega

theorem saturated (h : Change i j i j a b c d) :
    c + i = a ∧ d + j = b := by
  obtain ⟨-, -, -, -, u, v, hu, hv, h₁, h₂, -⟩ := h
  omega

theorem left_inert (h : Change 1 0 x y a b c d) :
    c + x = a ∧ d + x = b + 1 := by
  obtain ⟨_, _, _, _, u, v, hu, hv, h₁, h₂, h₃⟩ := h
  omega

theorem right_inert (h : Change 0 1 x y a b c d) :
    c + y = a + 1 ∧ d + y = b := by
  obtain ⟨_, _, _, _, u, v, hu, hv, h₁, h₂, h₃⟩ := h
  omega

theorem split_update (h : Change 1 1 x y a b c d) :
    ∃ e ≤ 1, c + x + y = a + e ∧ d + x + y = b + e ∧ (0 < x + y → e = 1) := by
  obtain ⟨_, _, _, _, u, v, hu, hv, h₁, h₂, h₃⟩ := h
  exact ⟨u+y, h₁, by omega, by omega, by omega⟩

/-- An old class on each active, nonempty side has nonzero evaluation. -/
def Detected (a b i j c d : ℕ) :=
  Change i j (min a i) (min b j) a b c d

theorem optimal_pair (h : Detected a b (min a 1) (min b 1) c d) :
    c = a - 1 ∧ d = b - 1 := by
  unfold Detected at h
  rw [← min_assoc, min_self, ← min_assoc, min_self] at h
  obtain ⟨h₁,h₂⟩ := saturated h
  omega

/-- A choice of Frobenius signs before selecting any prime. -/
theorem choose_signs (a b r : ℕ) (hr : r ≤ 1) (ha : excess a b ≤ r) :
    ∃ i ≤ 1, ∃ j ≤ 1, ∀ c d, Detected a b i j c d → c + d = r := by
  by_cases e : excess a b = r
  · refine ⟨min a 1, by omega, min b 1, by omega, fun c d h => ?_⟩
    obtain ⟨hc, hd⟩ := optimal_pair h
    exact (congrArg₂ Nat.add hc hd).trans e
  unfold excess at *
  by_cases hone : a + b = 1
  · refine ⟨0, by decide, 0, by decide, fun c d h => ?_⟩
    simp only [Detected, Nat.min_zero] at h
    obtain ⟨hc,hd⟩ := saturated h
    omega
  · refine ⟨1, by decide, 0, by decide, fun c d h => ?_⟩
    obtain ⟨hc,hd⟩ := left_inert h
    omega

theorem one_place_iff (a b r : ℕ) (hr : r ≤ 1)
    (realize : ∀ i ≤ 1, ∀ j ≤ 1, ∃ c d, Detected a b i j c d) :
    (∃ i ≤ 1, ∃ j ≤ 1, ∃ x y c d, Change i j x y a b c d ∧ c + d = r) ↔
      excess a b ≤ r := by
  constructor
  · rintro ⟨i, hi, j, hj, x, y, c, d, h, e⟩
    obtain ⟨hc,hd⟩ := obligatory h hi hj
    unfold excess
    omega
  · intro ha
    obtain ⟨i, hi, j, hj, win⟩ := choose_signs a b r hr ha
    obtain ⟨c,d,h⟩ := realize i hi j hj
    exact ⟨i,hi,j,hj,_,_,c,d,h,win c d h⟩

/-- Orient the isogeny so the rational kernel is on the source.
The torsion class on the dual side has nonzero ramified projection. -/
def TorsionChange (j x y a b c d : ℕ) : Prop :=
  Change 1 j x y a b c d ∧ d + y = b + 1 ∧ x = 0

theorem torsion_formula (h : TorsionChange j x y a b c d) :
    c + y = a + j ∧ d + y = b + 1 := by
  obtain ⟨⟨_, _, _, _, u, v, hu, hv, h₁, h₂, h₃⟩, hd, hx⟩ := h
  omega

def torsionFloor (a b : ℕ) := a + (b - 1)

theorem torsion_lower (hj : j ≤ 1) (h : TorsionChange j x y a b c d) :
    torsionFloor a b + 1 ≤ c + d := by
  obtain ⟨hc,hd⟩ := torsion_formula h
  obtain ⟨⟨_, _, _, _, -⟩, -, -⟩ := h
  unfold torsionFloor
  omega

theorem choose_torsion (a b r : ℕ) (hr : r ≤ 1) (h : torsionFloor a b ≤ r) :
    ∃ j ≤ 1, ∀ x c d, TorsionChange j x (min b j) a b c d → c + d = r + 1 := by
  unfold torsionFloor at h
  by_cases ha : a + b = r
  · refine ⟨0, by decide, fun x c d e => ?_⟩
    obtain ⟨hc,hd⟩ := torsion_formula e
    omega
  · refine ⟨1, by decide, fun x c d e => ?_⟩
    obtain ⟨hc,hd⟩ := torsion_formula e
    omega

/-- A concrete global ratio wall, independent of the new local line. -/
theorem four_bad_places (a b : ℕ) (localTerm primeTerm : ℤ)
    (h₃ : 0 ≤ localTerm) (hp : -1 ≤ primeTerm)
    (h : (a : ℤ) - b = -1 + 4 + localTerm + primeTerm) : 2 ≤ a := by
  omega

end OddPrimeSelmerLifting

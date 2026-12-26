import GraphMatroidZenithCore.LatinReplace

/-! The error carried by an unpaired long color. -/

noncomputable section
namespace GraphMatroidZenith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {p : ℕ}

def latinDelta (p : ℕ) (D : LatinBoard ι) : ℤ :=
  (Fintype.card ι : ℤ) * latinPower ℤ p D -
    ((p-1).factorial : ℤ)^Fintype.card ι * latinDetWeight p D

theorem latinDelta_live {D : LatinBoard ι} (hd : ∀ e, D e ≤ 1) (h : latinDelta p D ≠ 0) :
    LatinLively p D := by
  by_cases hn : latinPower ℤ p D = 0
  · by_cases hr : LatinRegular p D
    · refine ⟨hr,Or.inr ?_⟩
      intro h'
      simp [latinDelta,latinDetWeight,hn,hr,h'] at h
    · simp [latinDelta,latinDetWeight,hn,hr] at h
  · exact ⟨latinPower_regular hd hn,Or.inl hn⟩

theorem latinDelta_two [Fact p.Prime] [Nonempty ι] {D : LatinBoard ι} (hd : ∀ e, D e ≤ 1) :
    (p : ℤ)^2 ∣ latinDelta p D := by
  by_cases h : latinDelta p D = 0
  · simp [h]
  have hr := (latinDelta_live hd h).1
  simp only [latinDelta,latinDetWeight,hr,↓reduceIte]
  exact latinSingle hr

end GraphMatroidZenith

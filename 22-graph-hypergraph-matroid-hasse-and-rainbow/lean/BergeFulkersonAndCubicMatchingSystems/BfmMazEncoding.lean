import BergeFulkersonAndCubicMatchingSystems.BfmCore
import BergeFulkersonAndCubicMatchingSystems.BfmMazLift

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Maz

/-! Nonnegative degree-one weights and Boolean matching indicators
are interchangeable. In particular, all incidence-table conclusions
transport to cubic multigraphs without a simplicity restriction. -/

variable {V E : Type} {G : Graph V E}

def indicator (x : E → ℕ) (e : E) : Bool := decide (x e = 1)

theorem indicator_roundtrip {x : E → ℕ} (hx : PM G x) (e : E) :
    (indicator x e).toNat = x e := by
  have he := pm_binary hx e
  unfold indicator
  cases h : x e
  · rfl
  next n =>
    have hn : n = 0 := by omega
    subst n
    rfl

theorem to_perfect {x : E → ℕ} (hx : PM G x) : Bfm.Perfect G.star (indicator x) := by
  intro v
  unfold Bfm.One
  simp only [indicator_roundtrip hx]
  exact hx v

theorem from_perfect {m : E → Bool} (h : Bfm.Perfect G.star m) :
    PM G (fun e => (m e).toNat) := h

theorem bf_star (G : Graph V E) : BF G ↔ Bfm.BF G.star := by
  constructor
  · rintro ⟨m,hc,hd⟩
    refine ⟨fun i => indicator (m i), fun i => to_perfect (hc i), fun e => ?_⟩
    unfold Bfm.Twice
    simp only [fun i => indicator_roundtrip (hc i) e]
    exact hd e
  · rintro ⟨m,hc,hd⟩
    exact ⟨fun i e => (m i e).toNat, fun i => from_perfect (hc i), hd⟩

theorem five_star (G : Graph V E) : FiveCover G ↔ Bfm.Five G.star := by
  constructor
  · rintro ⟨m,hc,hd⟩
    refine ⟨fun i => indicator (m i), fun i => to_perfect (hc i), fun e => ?_⟩
    by_contra hn
    have h : ∀ i, m i e = 0 := by
      intro i
      have h₁ := pm_binary (hc i) e
      have h₂ : m i e ≠ 1 := fun h => hn ⟨i, by simp [indicator,h]⟩
      omega
    have he := hd e
    simp [five,h] at he
  · rintro ⟨m,hc,hd⟩
    refine ⟨fun i e => (m i e).toNat, fun i => from_perfect (hc i), fun e => ?_⟩
    obtain ⟨i,hi⟩ := hd e
    change 1 ≤ (m 0 e).toNat + (m 1 e).toNat + (m 2 e).toNat +
      (m 3 e).toNat + (m 4 e).toNat
    fin_cases i
    · change m 0 e = true at hi
      rw [hi]
      simp only [Bool.toNat_true]
      omega
    · change m 1 e = true at hi
      rw [hi]
      simp only [Bool.toNat_true]
      omega
    · change m 2 e = true at hi
      rw [hi]
      simp only [Bool.toNat_true]
      omega
    · change m 3 e = true at hi
      rw [hi]
      simp only [Bool.toNat_true]
      omega
    · change m 4 e = true at hi
      rw [hi]
      simp only [Bool.toNat_true]
      omega

theorem universal_star_equivalence :
    Universal (fun G => Bfm.BF G.star) ↔ Universal (fun G => Bfm.Five G.star) := by
  constructor
  · intro h X Y _ _ H hb
    exact Bfm.bfFive (h H hb)
  · intro h X Y _ _ H hb
    apply (bf_star H).mp
    apply mazzuoccolo.mpr _ H hb
    intro A B _ _ K hk
    exact (five_star K).mpr (h K hk)

theorem bf_fan_raspaud (h : BF G) : Bfm.FR G.star := Bfm.bfFR ((bf_star G).mp h)

theorem petersen_three_conclusions :
    Bfm.BF petersen.star ∧ Bfm.Five petersen.star ∧ Bfm.FR petersen.star :=
  ⟨(bf_star _).mp petersen_bf, (five_star _).mp petersen_five, bf_fan_raspaud petersen_bf⟩

end Bfm.Maz

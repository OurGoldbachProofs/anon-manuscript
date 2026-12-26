import AlgebraicLifting.HStar.Hibi

/-! Lattice points in a half-open fundamental box with integral coordinates
on a prescribed set of rays. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStarV7

open Ehrhart HStar MixedVolume Finset Polynomial
open scoped Pointwise

variable {β ι : Type} [Fintype β] (F : Frame β ι)

def admissible (m : β → Prop) (x : β → ℝ) : Prop :=
  ∀ i, m i → ∃ n : ℤ, x i = (n : ℝ)

def markedBox (m : β → Prop) (q : Space ι) (k : ℕ) :=
  {y : F.Box (F.coord q) // admissible m (F.coord (castGrid y.val)) ∧ y.val.1.toNat = k}

def special (m : β → Prop) (q : Space ι) (k : ℕ) : ℕ :=
  Nat.card (markedBox F m q k)

def posRays (z : β → ℝ) := univ.filter fun i => 0 < z i

def outside (z u : β → ℝ) := (univ.filter fun i => z i = 0 ∧ u i < 0).card

theorem integral_endpoint {t x : ℝ} (h : window t x) :
    (∃ n : ℤ, x = (n : ℝ)) ↔ x = 0 ∨ x = 1 := by
  constructor
  · rintro ⟨n,rfl⟩
    have hn : 0 ≤ n := by exact_mod_cast h.1.1
    have hn' : n ≤ 1 := by exact_mod_cast sub_nonneg.mp h.2.1
    rcases (show n = 0 ∨ n = 1 by omega) with h|h <;> simp [h]
  rintro (rfl|rfl)
  · exact ⟨0,by simp⟩
  exact ⟨1,by simp⟩

end AlgebraicLifting.HStarV7

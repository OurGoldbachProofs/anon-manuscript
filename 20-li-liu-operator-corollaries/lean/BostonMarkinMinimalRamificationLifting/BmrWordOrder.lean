import BostonMarkinMinimalRamificationLifting.BmrWordRing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

variable {R ι : Type} [CommRing R]

def deep (n : ℕ) (a : Words R ι) : Prop :=
  ∀ w, w.length < n → a w = 0

theorem depth_zero (a : Words R ι) : deep 0 a := fun _ h => (Nat.not_lt_zero _ h).elim

theorem depth_one (a : Words R ι) : deep 1 a ↔ a [] = 0 := by
  refine ⟨fun h => h [] (by simp), ?_⟩
  rintro h (_|⟨i,w⟩) hw
  · exact h
  · simp at hw

theorem deep_weak {m n : ℕ} {a : Words R ι} (h : deep n a) (hm : m ≤ n) :
    deep m a := fun w hw => h w (hw.trans_le hm)

theorem deep_sub {n : ℕ} {a b : Words R ι} (ha : deep n a) (hb : deep n b) :
    deep n (a-b) := by
  intro w hw
  change a w - b w = 0
  rw [ha w hw, hb w hw, sub_self]

theorem fox_depth (i : ι) {n : ℕ} {a : Words R ι} (h : deep (n+1) a) :
    deep n (fox i a) := fun w hw => h (i :: w) (by simpa using hw)

end BostonMarkinMinimalRamificationLifting

end

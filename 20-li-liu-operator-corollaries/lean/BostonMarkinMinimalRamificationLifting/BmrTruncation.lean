import BostonMarkinMinimalRamificationLifting.BmrWordValuation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

variable {R ι : Type} [CommRing R]

def agree (n : ℕ) (a b : Words R ι) : Prop := ∀ w, w.length ≤ n → a w = b w

theorem agree_iff {n : ℕ} {a b : Words R ι} :
    agree n a b ↔ deep (n+1) (a-b) := by
  constructor
  · intro h w hw
    exact sub_eq_zero.mpr (h w (by omega))
  · intro h w hw
    exact sub_eq_zero.mp (h w (by omega))

theorem agree_product {n : ℕ} {a b c d : Words R ι} (hab : agree n a b) (hcd : agree n c d) :
    agree n (a*c) (b*d) := by
  rw [agree_iff, show a*c - b*d = (a-b)*c - b*(d-c) by noncomm_ring]
  have hdc : agree n d c := fun w hw => (hcd w hw).symm
  apply deep_sub
  · simpa using sandwich (agree_iff.mp hab) 1 c
  · simpa using sandwich (agree_iff.mp hdc) b 1

def truncation (R ι : Type) [CommRing R] (n : ℕ) : RingCon (Words R ι) where
  r := agree n
  iseqv :=
    ⟨fun _ _ _ => rfl, fun h w hw => (h w hw).symm,
     fun h k w hw => (h w hw).trans (k w hw)⟩
  add' h k w hw := congrArg₂ (· + ·) (h w hw) (k w hw)
  mul' := agree_product

abbrev Magnus (R ι : Type) [CommRing R] (n : ℕ) := (truncation R ι n).Quotient

def cut (n : ℕ) : Words R ι →+* Magnus R ι n := (truncation R ι n).mk'

theorem cut_eq {n : ℕ} {a b : Words R ι} : cut n a = cut n b ↔ agree n a b :=
  (truncation R ι n).eq

theorem cut_onto (c : ℕ) : Function.Surjective (cut c : Words R ι → Magnus R ι c) :=
  (truncation R ι c).mk'_surjective

end BostonMarkinMinimalRamificationLifting

end

module

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmResidues
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

def encode (d : ℕ) (r : Fin (2^d)) (i : Fin d) : Fin 2 :=
  ⟨bit r.val i.val,Nat.mod_lt _ (by decide)⟩

theorem coding_bijection (d : ℕ) : Function.Bijective (encode d) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro r s h
    have he : r.val ≡ s.val [MOD 2^d] := by
      apply (binary_coding _ _ _).mpr
      intro i hi
      exact congrArg Fin.val (congrFun h ⟨i,hi⟩)
    exact Fin.ext (he.eq_of_lt_of_lt r.isLt s.isLt)
  · simp

theorem all_finite_words (w : ℕ → Fin 2) (d : ℕ) :
    ∃ m : ℕ, m < 2^d ∧ ∀ i < d, bit m i = (w i).val := by
  obtain ⟨r,hr⟩ := (coding_bijection d).2 (fun i => w i.val)
  exact ⟨r.val,r.isLt,fun i hi => congrArg Fin.val (congrFun hr ⟨i,hi⟩)⟩

end Iwm

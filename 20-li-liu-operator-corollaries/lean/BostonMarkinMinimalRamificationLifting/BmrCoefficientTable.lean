import BostonMarkinMinimalRamificationLifting.BmrTruncation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

variable {R ι : Type} [CommRing R] {c m n : ℕ}

abbrev ShortWord (ι : Type) (c : ℕ) := {w : List ι // w.length ≤ c}

def table (a : Magnus R ι c) : ShortWord ι c → R :=
  fun w => ((cut_onto c a).choose) w.val

theorem table_cut (a : Words R ι) (w : ShortWord ι c) :
    table (cut c a) w = a w.val :=
  cut_eq.mp ((cut_onto c _).choose_spec) _ w.property

theorem table_injective : Function.Injective (table : Magnus R ι c → ShortWord ι c → R) := by
  intro a b h
  obtain ⟨x,rfl⟩ := cut_onto c a
  obtain ⟨y,rfl⟩ := cut_onto c b
  apply cut_eq.mpr
  intro w hw
  exact (table_cut x ⟨w,hw⟩).symm.trans ((congrFun h _).trans (table_cut y ⟨w,hw⟩))

def pad (f : ShortWord ι c → R) : Words R ι :=
  fun w => if hw : w.length ≤ c then f ⟨w,hw⟩ else 0

theorem recover (f : ShortWord ι c → R) : table (cut c (pad f)) = f := by
  funext w
  rw [table_cut]
  simp [pad,w.property]

def tableEquiv (R ι : Type) [CommRing R] (c : ℕ) : Magnus R ι c ≃ (ShortWord ι c → R) where
  toFun := table
  invFun f := cut c (pad f)
  left_inv x := table_injective (recover (table x))
  right_inv := recover

end BostonMarkinMinimalRamificationLifting

end

import BostonMarkinMinimalRamificationLifting.BmrTruncation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

variable {R ι : Type} [CommRing R] {n : ℕ}

theorem fox_add (i : ι) (a b : Words R ι) :
    fox i (a+b) = fox i a + fox i b := rfl

theorem fox_leibniz (i : ι) (a b : Words R ι) :
    fox i (a*b) = times (a []) (fox i b) + fox i a * b := fox_product i a b

theorem fox_drops (i : ι) {a b : Words R ι} (h : cut (n+1) a = cut (n+1) b) :
    cut n (fox i a) = cut n (fox i b) :=
  cut_eq.mpr fun w hw => cut_eq.mp h (i::w) (by simpa using hw)

def derivative (i : ι) (a : Magnus R ι (n+1)) : Magnus R ι n :=
  cut n (fox i ((cut_onto (n+1) a).choose))

theorem derivative_cut (i : ι) (a : Words R ι) :
    derivative i (cut (n+1) a) = cut n (fox i a) :=
  fox_drops i ((cut_onto (n+1) _).choose_spec)

theorem derivative_add (i : ι) (a b : Magnus R ι (n+1)) :
    derivative i (a+b) = derivative i a + derivative i b := by
  obtain ⟨x,rfl⟩ := cut_onto (n+1) a
  obtain ⟨y,rfl⟩ := cut_onto (n+1) b
  rw [← map_add, derivative_cut, derivative_cut, derivative_cut, fox_add, map_add]

end BostonMarkinMinimalRamificationLifting

end

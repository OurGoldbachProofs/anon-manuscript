import BostonMarkinMinimalRamificationLifting.BmrTruncation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

variable {R ι : Type} [CommRing R] {c m n : ℕ}

def filtered (n : ℕ) (x : Magnus R ι c) : Prop :=
  ∃ a : Words R ι, deep n a ∧ cut c a = x

theorem filtered_all (x : Magnus R ι c) : filtered 0 x := by
  obtain ⟨a,ha⟩ := cut_onto c x
  exact ⟨a,depth_zero _,ha⟩

theorem filtered_zero (n : ℕ) : filtered n (0 : Magnus R ι c) :=
  ⟨0,fun _ _ => rfl,map_zero _⟩

theorem filtered_weaken {x : Magnus R ι c} (h : filtered n x) (hm : m ≤ n) : filtered m x := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨a,deep_weak ha hm,rfl⟩

theorem filtered_sub {x y : Magnus R ι c} (hx : filtered n x) (hy : filtered n y) :
    filtered n (x-y) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  exact ⟨a-b,deep_sub ha hb,map_sub _ _ _⟩

theorem filtered_mul {x y : Magnus R ι c} (hx : filtered m x) (hy : filtered n y) :
    filtered (m+n) (x*y) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  exact ⟨a*b,deep_product ha hb,map_mul _ _ _⟩

theorem filtered_right {x : Magnus R ι c} (hx : filtered n x) (y : Magnus R ι c) :
    filtered n (x*y) := filtered_mul hx (filtered_all y)

theorem filtered_pow {x : Magnus R ι c} (hx : filtered n x) (k : ℕ) :
    filtered (k*n) (x^k) := by
  obtain ⟨a,ha,rfl⟩ := hx
  exact ⟨a^k,deep_power ha k,map_pow _ _ _⟩

end BostonMarkinMinimalRamificationLifting

end

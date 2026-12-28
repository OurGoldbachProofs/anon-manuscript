import BostonMarkinMinimalRamificationLifting.BmrLayers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

variable {R ι : Type} [CommRing R] {c m n : ℕ}

def augmentation : Words R ι →+* R where
  toFun a := a []
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def constantTerm : Magnus R ι c →+* R :=
  (truncation R ι c).lift augmentation (by
    intro a b h
    exact h [] (by simp))

theorem augmentation_ideal (x : Magnus R ι c) : filtered 1 x ↔ constantTerm x = 0 := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact (depth_one a).mp ha
  · obtain ⟨a,rfl⟩ := cut_onto c x
    exact fun h => ⟨a,(depth_one a).mpr h,rfl⟩

theorem vanishing_layer {x : Magnus R ι c} (h : filtered n x) (hc : c < n) : x = 0 := by
  obtain ⟨a,ha,rfl⟩ := h
  rw [← map_zero (cut c), cut_eq]
  exact fun w hw => ha w (hw.trans_lt hc)

theorem nil_augmentation {x : Magnus R ι c} (h : filtered 1 x) : x^(c+1) = 0 :=
  vanishing_layer (filtered_pow h _) (by omega)

theorem unit_lift {x : Magnus R ι c} (h : constantTerm x = 1) : IsUnit x := by
  have hy : filtered 1 (x-1) := (augmentation_ideal _).mpr (by rw [map_sub,h,map_one,sub_self])
  have hz : IsNilpotent (x-1) := ⟨_,nil_augmentation hy⟩
  simpa using hz.isUnit_one_add

end BostonMarkinMinimalRamificationLifting

end

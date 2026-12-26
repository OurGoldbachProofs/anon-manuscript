import Init
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace NumberFieldTwoTorsionV4.Fibres

def large : List Nat := [7,11,13,14,15]

theorem three_meet : ∀ x ∈ large, ∀ y ∈ large, ∀ z ∈ large,
    x &&& y &&& z ≠ 0 := by decide +kernel

def small : List Nat := [1,2,3,4,5,6,8,9,10,12]

theorem unique_hit (x y z : Nat) (hx : 0 < x) (bound : x ≤ 15)
    (hy : y ∈ large) (hz : z ∈ large) (empty : x &&& y &&& z = 0) :
    x ∈ small ∧ x &&& (y &&& z) = 0 := by
  have split : ∀ n ∈ List.range 16, n = 0 ∨ n ∈ small ∨ n ∈ large := by decide +kernel
  constructor
  · rcases split x (List.mem_range.mpr (by omega)) with h | h | h
    · omega
    · exact h
    · exact False.elim (three_meet x h y hy z hz empty)
  · rwa [← Nat.and_assoc]

theorem covering {I : Type} (x y z : I → Nat) (p q r : I → Prop)
    (a : ∀ i, ¬p i → x i ∈ large) (b : ∀ i, ¬q i → y i ∈ large)
    (c : ∀ i, ¬r i → z i ∈ large) (bad : ∀ i, x i &&& y i &&& z i = 0) :
    ∀ i, p i ∨ q i ∨ r i := by
  intro i
  apply Classical.byContradiction
  intro h
  exact three_meet _ (a i (fun u => h (.inl u))) _ (b i (fun u => h (.inr (.inl u))))
    _ (c i (fun u => h (.inr (.inr u)))) (bad i)

/-- With the third response prescribed, the first two must already
have at most one common sign at every ordinary fibre of the third. -/
theorem two_hit : ∀ x ∈ List.range 16, ∀ y ∈ List.range 16,
    ∀ z ∈ large, x &&& y &&& z = 0 → x &&& y ∈ [0,1,2,4,8] := by
  decide +kernel

theorem four_sqrt_two : (0xaaeefa00 : Nat) &&& 0xafbbaa &&& 0xaf00aaee &&& 0xbbaa00fa = 0 := by
  decide +kernel
theorem four_sqrt_three : (0xdeedcc : Nat) &&& 0xccedde00 &&& 0xbfbb00fb &&& 0xed00ccde = 0 := by
  decide +kernel
theorem four_sqrt_five : (0xeb00aabb : Nat) &&& 0xaabbbe00 &&& 0x7fdf5f &&& 0xeeaa00be = 0 := by
  decide +kernel

end NumberFieldTwoTorsionV4.Fibres

module

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmCylinders

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

def survives (m d : ℕ) : Bool :=
  (List.range (d+1)).all fun i =>
    decide (2 * path m d * 2^d * 3^i < (2 * path m i + 1) * 2^i * 3^d)

theorem edge_test (m d i : ℕ) :
    edge m d < cap m i ↔
    2 * path m d * 2^d * 3^i < (2 * path m i + 1) * 2^i * 3^d := by
  unfold edge cap
  rw [div_pow,div_pow]
  field_simp
  norm_cast
  ring_nf

theorem survives_iff (m d : ℕ) :
    survives m d = true ↔ ∃ x : ℝ, 0 ≤ x ∧ ⌊x⌋₊ = m ∧ prefixOK x d := by
  unfold survives
  simp only [List.all_eq_true,List.mem_range, Nat.lt_succ_iff,decide_eq_true_eq,← edge_test]
  constructor
  · intro h
    have hp : 0 ≤ edge m d := by unfold edge; positivity
    exact ⟨_,hp,(exact_prefix hp).mpr ⟨le_rfl,h⟩⟩
  · rintro ⟨x,hx,h⟩
    obtain ⟨he,hl⟩ := (exact_prefix hx).mp h
    exact fun i hi => he.trans_lt (hl i hi)

def countSeeds (X d : ℕ) : ℕ :=
  ((List.range X).filter fun m => survives m d).length

theorem census :
    [countSeeds 2 1, countSeeds 4 2, countSeeds 8 3, countSeeds 16 4, countSeeds 32 5,
      countSeeds 64 6, countSeeds 128 7, countSeeds 256 8] = [2,3,5,8,12,18,27,40] := by
  decide +kernel

end Iwm

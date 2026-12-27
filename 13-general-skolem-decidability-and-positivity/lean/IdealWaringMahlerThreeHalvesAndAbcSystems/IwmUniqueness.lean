module

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmParity
public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmResidues

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

theorem orbit_separates {x y : ℝ} (h : ∀ n, |orbit 3 2 x n - orbit 3 2 y n| ≤ 1) :
    x = y := by
  by_contra hn
  obtain ⟨n,hn'⟩ := eventually_large (q := 2) (p := 3) (by decide) (by decide)
    (abs_pos.mpr (sub_ne_zero.mpr hn)) 1
  have hh := h n
  unfold orbit at hh hn'
  rw [← sub_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((↑(3:ℕ):ℝ)/↑(2:ℕ))^n)] at hh
  exact (hn' n le_rfl).not_ge hh

theorem z_unique {x y : ℝ} (hx : ZNumber x) (hy : ZNumber y) (he : ⌊x⌋₊ = ⌊y⌋₊) :
    x = y := by
  apply orbit_separates
  intro n
  rw [← decomposition hx.1.le, ← decomposition hy.1.le, integer_trajectory hx,
    integer_trajectory hy,he,add_sub_add_left_eq_sub,abs_le]
  have a : 0 ≤ frac 3 2 x n := Int.fract_nonneg _
  have b : 0 ≤ frac 3 2 y n := Int.fract_nonneg _
  constructor <;> linarith [hx.2 n,hy.2 n]

theorem z_countable : Set.Countable {x | ZNumber x} := by
  refine Set.countable_iff_exists_injective.mpr ⟨fun x => ⌊x.val⌋₊, ?_⟩
  exact fun x y h => Subtype.ext (z_unique x.property y.property h)

theorem positive_seed {x : ℝ} (h : ZNumber x) : 0 < ⌊x⌋₊ := by
  by_contra! bad
  have zero : ∀ i, path ⌊x⌋₊ i = 0 := by
    intro i
    induction i with
    | zero => exact Nat.eq_zero_of_le_zero bad
    | succ i ih => rw [path, ih]; rfl
  obtain ⟨n,hn⟩ := eventually_large (q := 2) (p := 3) (by decide) (by decide) h.1 1
  have hh := decomposition (p := 3) (q := 2) (n := n) h.1.le
  rw [integer_trajectory h, zero, Nat.cast_zero] at hh
  linarith [hn n le_rfl, h.2 n]

end Iwm

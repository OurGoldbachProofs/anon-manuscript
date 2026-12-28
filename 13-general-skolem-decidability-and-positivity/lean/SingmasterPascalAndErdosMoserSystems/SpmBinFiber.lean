module

public import SingmasterPascalAndErdosMoserSystems.SpmBinRows

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

/-- Coordinates of an entry greater than one. Both bounds are automatic by
`entry_bounds`. No convention on the infinite fibre of one is needed. -/
def fiber (t : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (t + 1)) ×ˢ (Finset.range (t + 1))).filter
    (fun x => x.1.choose x.2 = t)

def N (t : ℕ) : ℕ := (fiber t).card

def leftFiber (t : ℕ) : Finset (ℕ × ℕ) :=
  (fiber t).filter (fun x => 2 * x.2 ≤ x.1)

theorem mem_fiber {t n k : ℕ} (ht : 1 < t) :
    (n, k) ∈ fiber t ↔ n.choose k = t := by
  simp only [fiber, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have := entry_bounds (show 1 < n.choose k by omega)
  omega

theorem mem_leftFiber {t n k : ℕ} (ht : 1 < t) :
    (n, k) ∈ leftFiber t ↔ n.choose k = t ∧ 2 * k ≤ n := by
  rw [leftFiber, Finset.mem_filter, mem_fiber ht]

theorem left_bounds {t : ℕ} (ht : 1 < t) {x : ℕ × ℕ} (hx : x ∈ leftFiber t) :
    0 < x.2 ∧ 2 * x.2 ≤ x.1 ∧ x.1 ≤ t := by
  obtain ⟨a, b⟩ := (mem_leftFiber ht).mp hx
  have := entry_bounds (show 1 < x.1.choose x.2 by omega)
  omega

theorem occurrence_trivial {t : ℕ} (ht : 1 < t) :
    (t, 1) ∈ leftFiber t :=
  (mem_leftFiber ht).mpr ⟨Nat.choose_one_right t, by omega⟩

end Spm

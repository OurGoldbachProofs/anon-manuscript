import SolvableDescentAndGrunwaldSystems.SdgWangPowers
import SolvableDescentAndGrunwaldSystems.SdgLinearity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {V : Type*}

theorem necessary_even (s : Finset V) (k a : ℕ)
    (inv : V → ZMod (2*(4*2^k))) (hz : ∀ v ∈ s, inv v = 0)
    (hr : wangClass (4*2^k) a + ∑ v ∈ s, inv v = 0) : Even a := by
  rw [Finset.sum_eq_zero hz,add_zero] at hr
  exact (wang_dyadic k a).mp hr

theorem odd_grid_obstruction {X Y Z : Type*} (s : Finset V) (k : ℕ)
    (a : X → Y → Z → ℕ) (h : ∀ i j l, Odd (a i j l))
    (inv : V → X → Y → Z → ZMod (2*(4*2^k))) (hz : ∀ v ∈ s, ∀ i j l, inv v i j l = 0)
    (i : X) (j : Y) (l : Z) :
    wangClass (4*2^k) (a i j l) + ∑ v ∈ s, inv v i j l ≠ 0 := by
  rw [Finset.sum_eq_zero (fun v hv => hz v hv i j l),add_zero]
  exact full_at_two_excluded k _ (h i j l)

end SolvableDescentAndGrunwaldSystems

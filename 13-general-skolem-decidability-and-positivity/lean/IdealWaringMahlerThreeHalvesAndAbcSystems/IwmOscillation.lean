module

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmSpread

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

noncomputable def oscillation (p q : ℕ) (x : ℝ) :=
  Filter.limsup (frac p q x) Filter.atTop - Filter.liminf (frac p q x) Filter.atTop

theorem flatto_lagarias_pollington {p q : ℕ} {x : ℝ} (hq : 1 < q) (hp : q < p)
    (hc : p.Coprime q) (hx : 0 < x) : 1/(p:ℝ) ≤ oscillation p q x := by
  let f := frac p q x
  let l := Filter.liminf f Filter.atTop
  let u := Filter.limsup f Filter.atTop
  by_contra! bad
  change u-l < _ at bad
  obtain ⟨d,hd,hd'⟩ := exists_between bad
  let δ := (d-(u-l))/2
  have hδ : 0 < δ := by unfold δ; linarith
  have hlo : ∀ᶠ i in Filter.atTop, l-δ < f i :=
    Filter.eventually_lt_of_lt_liminf (sub_lt_self l hδ)
      (Filter.isBoundedUnder_of_eventually_ge (a := 0)
        (Filter.Eventually.of_forall fun _ => Int.fract_nonneg _))
  have hhi : ∀ᶠ i in Filter.atTop, f i < u+δ :=
    Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right u hδ)
      (Filter.isBoundedUnder_of_eventually_le (a := 1)
        (Filter.Eventually.of_forall fun _ => (Int.fract_lt_one _).le))
  exact no_narrow_interval hq hp hc hx (by unfold δ; linarith : u+δ-(l-δ) < 1/(p:ℝ))
    (hlo.and hhi)

theorem three_halves_oscillation {x : ℝ} (hx : 0 < x) : 1/3 ≤ oscillation 3 2 x := by
  simpa using flatto_lagarias_pollington (p := 3) (q := 2) (by decide) (by decide) (by decide) hx

end Iwm

import TwistCompatibility.Genus2.Local.Projection
import TwistCompatibility.Elliptic.Mixed.OddImage

noncomputable section
namespace TwistCompatibility.Genus2.Local.Edge
open Family Elliptic.Mixed.Isogeny
variable {p : ℕ} [Fact p.Prime]

/-- In the ground field the perturbation law follows from Hensel lifting. -/
theorem open_unit_square (hp : p ≠ 2) {x y : ℚ_[p]} (h : ‖y‖ < ‖x‖) :
    ∃ u : ℚ_[p], u ≠ 0 ∧ x-y = x*u^2 := by
  have hx := (norm_nonneg y).trans_lt h
  have hy : ‖y/x‖ < 1 := by rw [norm_div,div_lt_iff₀ hx,one_mul]; exact h
  let a : ℤ_[p] := ⟨y/x,hy.le⟩
  have hz : PadicInt.toZMod a = 0 := (Elliptic.Mixed.Isogeny.small_iff a).mpr hy
  have ho : PadicInt.toZMod (1-a) = 1 := by rw [map_sub,hz,map_one,sub_zero]
  have hs := lift_unit hp (1-a) (ho ▸ one_ne_zero) (by rw [ho]; simp)
  obtain ⟨u,hu⟩ := (isSquare_iff_exists_sq _).mp hs
  rw [PadicInt.coe_sub,PadicInt.coe_one] at hu
  have he : x-y = x*u^2 := by
    rw [← hu]
    change x-y = x*(1-y/x)
    have hn := norm_pos_iff.mp hx
    field_simp
  refine ⟨u,?_,he⟩
  intro e
  have hxy := sub_eq_zero.mp (by simpa [e] using he)
  exact h.ne (congrArg (‖·‖) hxy.symm)

def baseSymbols (hp : p ≠ 2) (χ : ℚ_[p] → Pair)
    (hm : ∀ {x y}, x ≠ 0 → y ≠ 0 → χ (x*y) = χ x + χ y)
    (hs : ∀ {x}, x ≠ 0 → IsSquare x → χ x = 0) : Symbols ℚ_[p] :=
  ⟨χ,hm,hs,fun h => open_unit_square hp h⟩

end TwistCompatibility.Genus2.Local.Edge

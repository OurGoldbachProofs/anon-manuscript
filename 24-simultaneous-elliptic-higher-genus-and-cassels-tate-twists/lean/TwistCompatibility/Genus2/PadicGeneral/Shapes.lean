import TwistCompatibility.Genus2.PadicGeneral.Patterns

noncomputable section
namespace TwistCompatibility.Genus2.PadicGeneral
open Elliptic.Odd
open scoped Classical
local notation "𝔽" => ZMod 2
local notation "SC" => Elliptic.Odd.Class
variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {d x y : ℚ_[p]} {z : Fin 5 → SC}
open Family (V Fiber)
open Local.Orbit (Mat J J_sq)
open Matrix hiding J
open Local.Orbit (Congruent form nilReps tally)

namespace Pairs

def bridgeCode (a b : 𝔽) : ℕ :=
  if a = 0 then (if b = 0 then 0 else 183) else (if b = 0 then 19 else 164)

theorem bridge_class (a b : 𝔽) :
    Congruent (form (label a b 0)) (J * (1 + transfer 1 (bridge a b 0))) := by
  have hm : J * (1 + transfer 1 (bridge a b 0)) = form (bridgeCode a b) := by
    ext i j
    simp only [transfer,Matrix.mul_apply,Matrix.add_apply,Fin.sum_univ_succ,
      Finset.univ_eq_empty,Finset.sum_empty,add_zero,J_entry]
    fin_cases i <;> fin_cases j <;> revert a b <;> decide +kernel
  rw [hm]
  exact Local.Orbit.same_profile
    ((by decide +kernel : ∀ a b, label a b 0 < 1024) a b)
    ((by decide +kernel : ∀ a b, bridgeCode a b < 1024) a b)
    ((by decide +kernel : ∀ a b, Local.Orbit.profile (label a b 0) =
      Local.Orbit.profile (bridgeCode a b)) a b)

theorem sextic_star (hr : Function.Injective r) {b : ℚ_[p]} (hb : ∀ i, r i ≠ b)
    (hd : d ≠ 0) {i j k : 𝔽}
    (hg : depths r = star i j 0) (hk : ∀ m, (cl (b - r m)).1 = (![0,0,0,0,k] : Fin 5 → 𝔽) m) :
    depths (Sextic.finite r b) = star i j k ∧
    (cl (Sextic.lead r b d)).1 = (cl d).1 + k := by
  constructor
  · funext m n
    rw [Sextic.parity_gap hr hb,hg,hk,hk]
    fin_cases m <;> fin_cases n <;> simp [star,CharTwo.add_self_eq_zero]
  rw [Sextic.parity_lead hb hd]
  simp [hk,Fin.sum_univ_succ]

theorem twisted_star (hp : p ≠ 2) (hr : Function.Injective r) {b : ℚ_[p]} (hb : ∀ i, r i ≠ b)
    (hd : d ≠ 0) {u : ℚ_[p]} (hu : cl u = (0,1)) (hn : u ≠ 0) {i j k : 𝔽}
    (hg : depths r = star i j 0) (hk : ∀ m, (cl (b - r m)).1 = (![0,0,0,0,k] : Fin 5 → 𝔽) m)
    (Δ : Mat) : Endpoints (Sextic.finite r b) (Sextic.lead r b d) u Δ ↔
      (cl d).1 = 1 ∧ Δ = transfer (1+k) (star i j k) := by
  obtain ⟨h₁,h₂⟩ := sextic_star hr hb hd hg hk
  exact star_ends hp (Sextic.injective hr b) (Sextic.leading_ne hb hd) hu hn h₁ h₂ Δ

end Pairs

end TwistCompatibility.Genus2.PadicGeneral

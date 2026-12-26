import TwistCompatibility.Genus2.PadicGeneral.Symmetry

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
open Family.PadicH (s total row)
variable {h : ℚ_[p]}

theorem J_entry (i j : Fin 4) : J i j = if i = j then 0 else 1 := by
  fin_cases i <;> fin_cases j <;> decide +kernel

def deltaH (h : ℚ_[p]) : Mat := transfer 1 (depths (centered h))

theorem inverseH (hp : p ≠ 2) (H : Separated h) (hu : (cl h).1 = 0) (hv : (cl d).1 = 1) :
    transfer (cl d).1 (depths (centered h)) * deltaH h = 1 := by
  rw [deltaH,hv,centered_depths hp H hu]
  have cases2 : ∀ t : 𝔽, t = 0 ∨ t = 1 := by decide +kernel
  rcases mutually_exclusive hp hu with ha|hb
  · rcases cases2 (cl (h+1)).1 with hb|hb <;> rw [ha,hb]
    all_goals ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  rcases cases2 (cl (h-1)).1 with ha|ha <;> rw [ha,hb]
  all_goals
    ext i j
    simp only [transfer,Matrix.mul_apply,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,
      add_zero,J_entry]
    fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxHeartbeats 1200000

theorem commuteH (t e a b c : 𝔽) (v : V) :
    Family.τ (transfer t (pattern e 0 a b c) *ᵥ v) =
      transfer t (pattern e 0 a b c) *ᵥ Family.τ v := by
  funext i
  fin_cases i <;> simp [Family.τ,transfer,columns,pattern,mulVec,dotProduct,Matrix.mul_apply,
    Fin.sum_univ_succ,J_entry] <;> grind

theorem ramified_image (hp : p ≠ 2) (H : Separated h) (hu : (cl h).1 = 0)
    (hd : d ≠ 0) (hv : (cl d).1 = 1) (w : Fiber 2) :
    w ∈ Family.PadicH.image h d ↔ w 1 = slope (centered h) d (deltaH h) *ᵥ w 0 := by
  rw [← centered_space,exact_graph hp H.inj hd (inverseH hp H hu hv)]

theorem ramified_admissible (hp : p ≠ 2) (H : Separated h) (hu : (cl h).1 = 0)
    (hs : IsSquare h) (hd : d ≠ 0) (hv : (cl d).1 = 1) :
    Family.Admissible (Family.PadicH.image h d) := by
  constructor
  · rw [← centered_space]
    exact graph_dimension hp H.inj hd (inverseH hp H hu hv)
  intro w hw
  rw [ramified_image hp H hu hd hv] at hw ⊢
  change Family.τ (w 1) = slope (centered h) d (deltaH h) *ᵥ Family.τ (w 0)
  rw [hw,slope,deltaH,centered_signs H hs,centered_depths hp H hu,
    ← mulVec_mulVec,← mulVec_mulVec,commuteH,commuteH]

theorem rule_fails (hp : p ≠ 2) (H : Separated h) (hu : (cl h).1 = 0)
    (hd : d ≠ 0) (hv : (cl d).1 = 1) (k : ℕ) (a : ℤ) (n : Bool → 𝔽) :
    ∃ w ∈ Family.PadicH.image h d, ¬ Family.localRule p k a n w := by
  let v : V := ![0,0,1,0]
  refine ⟨![v,slope (centered h) d (deltaH h) *ᵥ v], (ramified_image hp H hu hd hv _).mpr rfl,?_⟩
  intro he
  exact one_ne_zero (Family.plane_coordinates _ |>.mp he.1).2

end TwistCompatibility.Genus2.PadicGeneral

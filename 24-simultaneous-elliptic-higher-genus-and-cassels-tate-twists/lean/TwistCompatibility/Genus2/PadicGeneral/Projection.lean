import TwistCompatibility.Genus2.PadicGeneral.Orthogonal
import TwistCompatibility.Genus2.Family.PadicDischarge
import TwistCompatibility.Genus2.Local.OrbitClassification

noncomputable section
namespace TwistCompatibility.Genus2.PadicGeneral
open Elliptic.Odd
open scoped Classical
local notation "𝔽" => ZMod 2
local notation "SC" => Elliptic.Odd.Class
variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {d x y : ℚ_[p]} {z : Fin 5 → SC}
open Family (V Fiber)
open Local.Orbit (Mat J J_sq)
open Matrix

abbrev Five := Fin 5 → SC

def project : Five →ₗ[𝔽] Fiber 2 where
  toFun u := ![fun i => (u i.castSucc).1, fun i => (u i.castSucc).2]
  map_add' a b := by ext j i; fin_cases j <;> rfl
  map_smul' c a := by ext j i; fin_cases j <;> rfl

def space (r : Fin 5 → ℚ_[p]) (d : ℚ_[p]) := (image r d).map project

theorem sum_image (hz : z ∈ image r d) : ∑ i, z i = 0 := by
  induction hz using Submodule.span_induction with
  | mem b hb => obtain ⟨_,_,_,h⟩ := hb; exact h.1
  | zero => simp
  | add b c _ _ h k => simp [Finset.sum_add_distrib,h,k]
  | smul t b _ h => simp [← Finset.smul_sum,h]

theorem fifth (hz : ∑ i, z i = 0) : z 4 = z 0 + z 1 + z 2 + z 3 := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at hz
  rw [add_assoc,add_assoc,eq_comm,← CharTwo.add_eq_zero,add_assoc,add_assoc,add_assoc]
  exact hz

theorem project_injective {u : Five} (hz : ∑ i, z i = 0) (hu : ∑ i, u i = 0)
    (he : project z = project u) : z = u := by
  have h (i : Fin 4) : z i.castSucc = u i.castSucc :=
    Prod.ext (congrFun (congrFun he 0) i) (congrFun (congrFun he 1) i)
  funext i
  fin_cases i
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3
  change z 4 = u 4
  have h0 : z 0 = u 0 := h 0
  have h1 : z 1 = u 1 := h 1
  have h2 : z 2 = u 2 := h 2
  have h3 : z 3 = u 3 := h 3
  rw [fifth hz,fifth hu,h0,h1,h2,h3]

theorem unit_pair (e : 𝔽) {u : Five} (hz : ∑ i, z i = 0) (hu : ∑ i, u i = 0)
    (h : project z 0 = 0) :
    pairing e z u = Family.pairing (project z 1) (project u 0) := by
  have h0 : (z 0).1 = 0 := congrFun h 0
  have h1 : (z 1).1 = 0 := congrFun h 1
  have h2 : (z 2).1 = 0 := congrFun h 2
  have h3 : (z 3).1 = 0 := congrFun h 3
  simp [Family.pairing,Family.binary,project,dotProduct,pairing,Fin.sum_univ_succ,symbol,
    fifth hz,fifth hu,h0,h1,h2,h3]

theorem detects (v : V) (hv : ∀ w, Family.pairing v w = 0) : v = 0 := by
  have h0 := hv ![1,0,0,0]
  have h1 := hv ![0,1,0,0]
  have h2 := hv ![0,0,1,0]
  have h3 := hv ![0,0,0,1]
  simp [Family.pairing,Family.binary,dotProduct,Fin.sum_univ_succ] at h0 h1 h2 h3
  ext i
  fin_cases i <;> simp <;> grind

theorem no_vertical (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0)
    (onto : ∀ v : V, ∃ t ∈ space r d, t 0 = v) {s : Fiber 2} (hs : s ∈ space r d)
    (h : s 0 = 0) : s = 0 := by
  obtain ⟨u,hu,rfl⟩ := hs
  have he : project u 1 = 0 := by
    apply detects
    intro v
    obtain ⟨_,⟨w,hw,rfl⟩,rfl⟩ := onto v
    rw [← unit_pair (bit (-1 : ZMod p)) (sum_image hu) (sum_image hw) h]
    exact image_orthogonal hp hr hd hu hw
  funext i
  fin_cases i
  · exact h
  exact he

theorem graph_iff (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0) (f : V → V)
    (h : ∀ v : V, ![v,f v] ∈ space r d) (s : Fiber 2) :
    s ∈ space r d ↔ s 1 = f (s 0) := by
  constructor
  · intro hs
    have hz := no_vertical hp hr hd (fun v => ⟨_,h v,rfl⟩)
      ((space r d).sub_mem hs (h (s 0))) (sub_self (s 0))
    exact congrFun (sub_eq_zero.mp hz) 1
  intro hs
  have he : s = ![s 0,f (s 0)] := by funext i; fin_cases i; rfl; exact hs
  exact he.symm ▸ h (s 0)

end TwistCompatibility.Genus2.PadicGeneral

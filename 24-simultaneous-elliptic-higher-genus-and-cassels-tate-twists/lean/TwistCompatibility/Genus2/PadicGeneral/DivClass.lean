import TwistCompatibility.Genus2.PadicGeneral.DivPolar
import TwistCompatibility.Genus2.PadicGeneral.TreeSpan
import TwistCompatibility.Genus2.PadicGeneral.Install
import TwistCompatibility.Genus2.PadicGeneral.Witness

noncomputable section
namespace TwistCompatibility.Genus2.PadicGeneral.Mumford

open Polynomial Elliptic.Odd
open scoped Classical
local notation "SC" => Elliptic.Odd.Class
local notation "𝔽" => ZMod 2
variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {d x y : ℚ_[p]}
variable {u v w : ℚ_[p][X]}

open Module Matrix
variable {z : Five} {s : Family.Fiber 2}

/-- Each local divisor image is isotropic in the eight-dimensional space. -/
theorem rank_at_most_four (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0) :
    finrank 𝔽 (divisorSpan r d) ≤ 4 := by
  have hinf : divisorSpan r d ⊓ constants = ⊥ := by
    apply le_bot_iff.mp
    rintro _ ⟨hx,a,rfl⟩
    have hz : ∑ _ : Fin 5, a = 0 := span_trace hr hd hx
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,twice] at hz
    rw [hz,map_zero]
    exact Submodule.zero_mem _
  let W := divisorSpan r d ⊔ constants
  let B := form (bit (-1 : ZMod p))
  have hl : divisorSpan r d ≤ B.orthogonal W := by
    intro z hz
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro w hw
    obtain ⟨a,ha,_,⟨b,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hw
    change pairing _ (a + (fun _ => b)) z = 0
    rw [add_pair,isotropic hp hr hd ha hz,zero_add]
    exact (sym_zero _ b (span_trace hr hd hz)).2
  have he := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := B) W
  have hg := Submodule.finrank_sup_add_finrank_inf_eq (divisorSpan r d) constants
  rw [hinf,constants_rank,finrank_bot,add_zero] at hg
  have hf : finrank 𝔽 Five = 10 := by simp [Five,Module.finrank_pi_fintype,Module.finrank_prod]
  rw [show LinearMap.ker B = ⊥ from perfect _,inf_bot_eq,finrank_bot,hf,
    show finrank 𝔽 W = _ from hg] at he
  have aux (a b : ℕ) (h : a+2+b = 10+0) (k : a ≤ b) : a ≤ 4 := by omega
  exact aux _ _ he (Submodule.finrank_mono hl)

/-- A certificate found from the finite tests also covers closed quadratic points. -/
theorem finite_divisor_test (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0)
    (h : 4 ≤ finrank 𝔽 (space r d)) :
    represented r d z ↔ z ∈ Submodule.span 𝔽 (Sampling.generators r d : Set Five) := by
  rw [represented_iff hr hd,full_image hp hr hd h,Sampling.exact_span hp hr d]

/-- Project only after computing the complete degree-at-most-two image. -/
def projects (r : Fin 5 → ℚ_[p]) (d : ℚ_[p]) (s : Family.Fiber 2) : Prop :=
  ∃ u v, Reduced r d u v ∧ project (descent r d u) = s

theorem projects_iff (hr : Function.Injective r) (hd : d ≠ 0) :
    projects r d s ↔ s ∈ (divisorSpan r d).map project := by
  constructor
  · rintro ⟨u,v,h,rfl⟩
    exact ⟨_,(represented_iff hr hd).mp ⟨u,v,h,rfl⟩,rfl⟩
  rintro ⟨z,hz,rfl⟩
  obtain ⟨u,v,h,rfl⟩ := (represented_iff hr hd).mpr hz
  exact ⟨u,v,h,rfl⟩

theorem centered_iff {h : ℚ_[p]} (hp : p ≠ 2) (H : Separated h) (hd : d ≠ 0)
    (ha : Family.Admissible (Family.PadicH.image h d)) :
    projects (centered h) d s ↔ s ∈ Family.PadicH.image h d := by
  have he : 4 ≤ finrank 𝔽 (space (centered h) d) := by rw [centered_space,ha.dim]
  rw [projects_iff H.inj hd,full_image hp H.inj hd he]
  exact Iff.of_eq (congrArg (s ∈ ·) (centered_space h d))

theorem centered_pair_iff {h : ℚ_[p]} (H : Separated h) (B : Family.PadicH.Collision h d) :
    projects (centered h) d s ↔ s ∈ Family.PadicH.image h d := by
  rw [projects_iff H.inj (nonzero_norm B.unit),centered_collision H B]

theorem centered_graph_iff {h : ℚ_[p]} (hp : p ≠ 2) (H : Separated h) (hu : (cl h).1 = 0)
    (hd : d ≠ 0) (hv : (cl d).1 = 1) :
    projects (centered h) d s ↔
      s 1 = slope (centered h) d (deltaH h) *ᵥ s 0 := by
  rw [projects_iff H.inj hd,centered_ramified hp H hu hd hv,ramified_image hp H hu hd hv]

theorem curve_H_iff {a : ℤ} (hp : p ≠ 2) (ha : Squarefree a.natAbs) (hd : p ∣ a.natAbs) :
    projects (centered (121 : ℚ_[p])) ((2*a : ℤ) : ℚ_[p]) s ↔
      s ∈ Family.PadicH.image (121 : ℚ_[p]) ((2*a : ℤ) : ℚ_[p]) := by
  have he : Separated (121 : ℚ_[p]) := by
    simpa using (separated_nat (p := p) (n := 121) (by decide))
  exact centered_iff hp he (lead_odd hp ha hd).1 (curve_H hp ha hd)

attribute [local instance] fivePrime

theorem witness_iff (k : Fin 4) :
    projects (curve k) 5 s ↔ s 1 = slope (curve k) 5 (change k) *ᵥ s 0 := by
  obtain ⟨hr,he⟩ := checked_roots k
  have hp : (5:ℕ) ≠ 2 := by decide
  have hd : (5 : ℚ_[5]) ≠ 0 := by norm_num
  have hh : valTransfer (curve k) 5 * change k = 1 := by rw [he,checked_inverse]
  rw [projects_iff hr hd,graph_image hp hr hd hh]
  exact exact_graph hp hr hd hh s

end TwistCompatibility.Genus2.PadicGeneral.Mumford

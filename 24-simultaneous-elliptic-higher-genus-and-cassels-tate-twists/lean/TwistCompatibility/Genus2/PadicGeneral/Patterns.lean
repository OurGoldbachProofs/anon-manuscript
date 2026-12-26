import TwistCompatibility.Genus2.PadicGeneral.Arithmetic
import TwistCompatibility.Genus2.PadicGeneral.Stars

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

theorem alt_degrees (r : Fin 5 → ℚ_[p]) (d : ℚ_[p]) :
    (∀ i, formOf r d i i = 0) ↔
      ∀ i : Fin 4, ∑ j, depths r i.castSucc j = 0 := by
  let M := formOf r d
  have hs : M.IsSymm := val_symm r d
  have hr : Local.Orbit.pull J M = J + columns (cl d).1 (depths r) := by
    dsimp only [Local.Orbit.pull,M,formOf,valTransfer,transfer]
    rw [Local.Orbit.J_symm.eq,Local.Orbit.J_cancel,add_mul,one_mul,Matrix.mul_assoc,J_sq,mul_one]
  have he : Local.Orbit.pull J (Local.Orbit.pull J M) = M := by
    rw [← Local.Orbit.pull_mul,J_sq,Local.Orbit.pull_one]
  have hh : (∀ i, M i i = 0) ↔ ∀ i, Local.Orbit.pull J M i i = 0 :=
    ⟨Local.Orbit.pull_alternating J hs,fun h => he ▸
      Local.Orbit.pull_alternating J (Local.Orbit.pull_symm J hs) h⟩
  rw [hr] at hh
  simpa [J_entry,columns] using hh

theorem six_iff (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0)
    {u : ℚ_[p]} (hu : cl u = (0,1)) (hn : u ≠ 0) :
    (∃ Δ, Endpoints r d u Δ ∧ Congruent (form 6) (J * (1 + Δ))) ↔
      valTransfer r d ^ 2 = 1 ∧ valTransfer r d ≠ 1 ∧
        ∀ i : Fin 4, ∑ j, depths r i.castSucc j = 0 := by
  simp_rw [full_iff hp hr hd hu hn]
  rw [← alt_degrees]
  constructor
  · rintro ⟨_,⟨hs,rfl⟩,he⟩
    exact ⟨hs,(zero_diagonal _ (val_symm r d) ((sq _).symm.trans hs)).mp he⟩
  rintro ⟨hs,he⟩
  exact ⟨_,⟨hs,rfl⟩,(zero_diagonal _ (val_symm r d) ((sq _).symm.trans hs)).mpr he⟩

namespace Pairs

theorem star_ends (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0)
    {u : ℚ_[p]} (hu : cl u = (0,1)) (hn : u ≠ 0) {a b c t : 𝔽}
    (hg : depths r = star a b c) (ht : (cl d).1 = t+c) (Δ : Mat) :
    Endpoints r d u Δ ↔ t = 1 ∧ Δ = transfer (1+c) (star a b c) := by
  rw [full_iff hp hr hd hu hn,valTransfer,ht,hg,sq,square]
  rcases (by decide +kernel : ∀ t : 𝔽, t = 0 ∨ t = 1) t with rfl|rfl <;> simp

/-- Two components separated by a triple edge. The nearer pair of the
first triple is 01 and that of the second triple is 34. -/
def bridge (a b l : 𝔽) : Edges :=
  ![![0,l+a,l,0,0],![l+a,0,l,0,0],![l,l,0,0,0],![0,0,0,0,b],![0,0,0,b,0]]

theorem bridge_square (a b l t : 𝔽) :
    transfer t (bridge a b l) ^ 2 =
      !![t,l,l,0; l,t,l,0; l,l,t,0; 0,0,0,t] := by
  ext i j
  simp only [sq,transfer,Matrix.mul_apply,Fin.sum_univ_succ,Finset.univ_eq_empty,
    Finset.sum_empty,add_zero,J_entry]
  fin_cases i <;> fin_cases j <;> revert a b l t <;> decide +kernel

theorem bridge_ends (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0)
    {u : ℚ_[p]} (hu : cl u = (0,1)) (hn : u ≠ 0) {a b l : 𝔽}
    (hg : depths r = bridge a b l) (Δ : Mat) :
    Endpoints r d u Δ ↔ (cl d).1 = 1 ∧ l = 0 ∧ Δ = transfer 1 (bridge a b 0) := by
  rw [full_iff hp hr hd hu hn,valTransfer,hg,bridge_square]
  constructor
  · rintro ⟨he,rfl⟩
    have h1 : (cl d).1 = 1 := congrFun (congrFun he 0) 0
    have h0 : l = 0 := congrFun (congrFun he 0) 1
    exact ⟨h1,h0,by rw [h0,h1]⟩
  rintro ⟨ht,rfl,rfl⟩
  rw [ht]
  refine ⟨?_,rfl⟩
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

end Pairs

end TwistCompatibility.Genus2.PadicGeneral

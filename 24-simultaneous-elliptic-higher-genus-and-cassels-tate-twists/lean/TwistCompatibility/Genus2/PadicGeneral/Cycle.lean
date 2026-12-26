import TwistCompatibility.Genus2.PadicGeneral.Patterns

noncomputable section
namespace TwistCompatibility.Genus2.PadicGeneral.Cycle
open Elliptic.Odd Local.Orbit
local notation "𝔽" => ZMod 2

/-- Join two distinct indices when the valuation of their difference
has the same parity as the valuation of the leading coefficient. -/
def normalized (t : 𝔽) (g : Edges) : Edges :=
  fun i j => if i = j then 0 else 1 + (t + g i j)

def count (g : Edges) (i : Fin 5) : ℕ :=
  ∑ j, (g i j).val

/-- In a simple graph, exactly four vertices of degree two and one isolated
vertex amount to a four-cycle. -/
def Four (g : Edges) : Prop :=
  (∀ i, count g i = 0 ∨ count g i = 2) ∧ (∑ i, count g i) = 8

def evenGraph (a b c d e f : 𝔽) : Edges :=
  ![![0,a,b,c,a+b+c], ![a,0,d,e,a+d+e], ![b,d,0,f,b+d+f],
    ![c,e,f,0,c+e+f], ![a+b+c,a+d+e,b+d+f,c+e+f,0]]

def Even (g : Edges) := ∀ i : Fin 4, ∑ j, g i.castSucc j = 0

theorem even_of_four {g : Edges} (h : Four g) : Even g := by
  intro i
  have hs : ((count g i.castSucc : ℕ) : 𝔽) = ∑ j, g i.castSucc j := by
    simp [count,Nat.cast_sum]
  rw [← hs]
  rcases h.1 i.castSucc with he|he <;> rw [he] <;> decide +kernel

theorem recover {g : Edges} (hd : ∀ i, g i i = 0) (hs : ∀ i j, g i j = g j i)
    (he : Even g) :
    g = evenGraph (g 0 1) (g 0 2) (g 0 3) (g 1 2) (g 1 3) (g 2 3) := by
  have h0 := he 0
  have h1 := he 1
  have h2 := he 2
  have h3 := he 3
  simp [Fin.sum_univ_succ,hd,hs 1 0,hs 2 0,hs 3 0,hs 2 1,hs 3 1,hs 3 2] at h0 h1 h2 h3
  funext i j
  fin_cases i <;> fin_cases j <;> simp [evenGraph,hd] <;> grind

set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

theorem table (a b c d e f : 𝔽) :
    let g := evenGraph a b c d e f
    let T := transfer 1 g
    T * T = 1 ∧ T ≠ 1 ↔ Four g := by
  simp only [Four]
  revert a b c d e f
  decide +kernel

theorem test {g : Edges} (hd : ∀ i, g i i = 0) (hs : ∀ i j, g i j = g j i) :
    (transfer 1 g ^ 2 = 1 ∧ transfer 1 g ≠ 1 ∧ Even g) ↔ Four g := by
  by_cases he : Even g
  · rw [and_iff_left he,recover hd hs he,sq]
    exact table _ _ _ _ _ _
  simp [he,mt even_of_four he]

theorem normalized_degree (t : 𝔽) {g : Edges} (hd : ∀ i, g i i = 0) (i : Fin 5) :
    ∑ j, normalized t g i j = ∑ j, g i j := by
  fin_cases i <;> simp [normalized,Fin.sum_univ_succ,hd] <;> grind

theorem normalized_transfer (t : 𝔽) {g : Edges} (hd : ∀ i, g i i = 0) :
    transfer 1 (normalized t g) = transfer t g := by
  have hc : columns 1 (normalized t g) = columns t g := by
    ext i j
    simp only [columns,Matrix.of_apply,normalized_degree t hd]
    split
    · rfl
    rename_i h
    simp [normalized,Ne.symm h]
    grind
  rw [transfer,transfer,hc]

variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {d u : ℚ_[p]}

theorem arithmetic_iff (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0)
    (hu : cl u = (0,1)) (hn : u ≠ 0) :
    (∃ Δ, Endpoints r d u Δ ∧ Congruent (form 6) (J * (1 + Δ))) ↔
      Four (normalized (cl d).1 (depths r)) := by
  have h0 (i : Fin 5) : depths r i i = 0 := by simp [depths,cl_zero]
  have h1 (i : Fin 5) : normalized (cl d).1 (depths r) i i = 0 := by simp [normalized]
  have hs (i j : Fin 5) :
      normalized (cl d).1 (depths r) i j = normalized (cl d).1 (depths r) j i := by
    have hh : depths r i j = depths r j i := parity_same (norm_sub_rev _ _)
    simp only [normalized,hh,eq_comm]
  rw [six_iff hp hr hd hu hn,← test h1 hs,normalized_transfer _ h0]
  simp only [Even,normalized_degree _ h0,valTransfer]

end TwistCompatibility.Genus2.PadicGeneral.Cycle

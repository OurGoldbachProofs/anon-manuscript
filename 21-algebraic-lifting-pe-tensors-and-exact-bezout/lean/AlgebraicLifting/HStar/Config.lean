import AlgebraicLifting.LogConcave.FanSimple
import AlgebraicLifting.LogConcave.Slots

/-! A compact polytope of affine minorants, truncated from below. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar
open AlgebraicLifting.LogConcave LogConcave.Fan

open Finset MeasureTheory MixedVolume AlgebraicLifting.Convex Filter Topology Function
open scoped Pointwise
variable {d : ℕ} {α : Type}

def capRows (v : α → Fin d → ℝ) (o : α) : Option α → U d
  | none => -LinearMap.proj 0
  | some i => LinearMap.proj 0 + ∑ j : Fin d, (v i j - v o j) • LinearMap.proj j.succ

def MeetsAt (D : Chamber d (Option α)) (h : Option α → ℝ) (i j : Option α) :=
  ∃ x ∈ D.K h, D.L i x = h i ∧ D.L j x = h j

structure Cap (v : α → Fin d → ℝ) (o : α) where
  D : Chamber d (Option α)
  h : Option α → ℝ
  mem : h ∈ D.C
  rows : D.L = capRows v o
  separate : ∀ i, v i ∈ interior (convexHull ℝ (Set.range v)) → ¬MeetsAt D h (some i) none
  boundary : ∀ x ∈ D.K h, Disjoint
    (convexHull ℝ (v '' {i | D.L (some i) x = h (some i) ∧
      v i ∉ interior (convexHull ℝ (Set.range v))}))
    (interior (convexHull ℝ (Set.range v)))
  appears : ∀ i, ∃ x ∈ (D.K h).extremePoints ℝ, D.L (some i) x = h (some i) ∧ D.L none x ≠ h none

variable {v : α → Fin d → ℝ} {o : α}

namespace Cap

variable [Fintype α] [DecidableEq α]

def roof (B : Cap v o) : Finset (V d) := by
  classical
  exact (finite_vertices B.D.L B.h).toFinset.filter (fun x => B.D.L none x ≠ B.h none)

omit [DecidableEq α] in
theorem mem_roof (B : Cap v o) (x : V d) :
    x ∈ B.roof ↔ x ∈ (B.D.K B.h).extremePoints ℝ ∧ B.D.L none x ≠ B.h none := by
  classical
  simp [roof, Chamber.K]

def dualRow (B : Cap v o) (x : V d) (i : Option α) :=
  candidate B.D.L (active B.D.L B.h x) (Pi.single i 1)

def negative (B : Cap v o) (q : U d) (x : V d) : Finset (Option α) := by
  classical
  exact univ.filter (fun i => i ∈ active B.D.L B.h x ∧ q (B.dualRow x i) < 0)

def transverse (B : Cap v o) (q : U d) :=
  ∀ x ∈ B.roof, ∀ i ∈ active B.D.L B.h x, q (B.dualRow x i) ≠ 0

def layer (B : Cap v o) (q : U d) (k : ℕ) : Finset (V d) :=
  B.roof.filter (fun x => (B.negative q x).card = k)

end Cap
end AlgebraicLifting.HStar

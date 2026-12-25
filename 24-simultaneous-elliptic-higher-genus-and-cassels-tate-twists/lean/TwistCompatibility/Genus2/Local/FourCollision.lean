import TwistCompatibility.Genus2.Local.TreeSound

noncomputable section
namespace TwistCompatibility.Genus2.Local.Trees.FourCollision
open Curves Module
local notation "𝔹" => ZMod 2

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

def curve (d : ℤ) : Curve := ⟨[0,7,14,21,1],d,[],[]⟩
def zero : Sample := ⟨[pt 0,pt 7,pt 14,pt 21],[23,46,72,129]⟩
def one : Sample := ⟨[pt 0,pt 7,pt 14,pt 21],[25,35,67,134]⟩

def unram : Sample := ⟨[pt 0,pt 7,pt 14,⟨28,1,98,49,4,92⟩],[247,254,248,242]⟩
def other : Sample := ⟨[pt 0,pt 7,pt 21,⟨35,1,98,49,4,1748⟩],[249,243,246,250]⟩

def base := [7,14,8,1]
def next := [9,3,3,6]
def change := base.zipWith (· ^^^ ·) next

theorem ramified :
    Points 4 7 (curve 7) 1 zero ∧ Points 4 7 (curve 7) 3 one ∧ scalar 7 3 = 1 ∧
    rowSpace 8 zero.rows = rowSpace 8 (graph base) ∧
    rowSpace 8 one.rows = rowSpace 8 (graph next) ∧
    change = [14,13,11,7] ∧
    Pencil.operator change = Matrix.of (fun i j : Fin 4 => if i = j then (0 : 𝔹) else 1) := by
  refine ⟨actual (.inr rfl) (by decide +kernel),actual (.inr rfl) (by decide +kernel),
    by decide +kernel,Pencil.matching (by decide +kernel),Pencil.matching (by decide +kernel),
    by decide +kernel,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem unramified :
    Points 4 7 (curve 1) 1 unram ∧ Points 4 7 (curve 1) 3 other ∧
      finrank 𝔹 (rowSpace 8 unram.rows ⊓ rowSpace 8 other.rows : Submodule 𝔹 _) = 3 := by
  have ha : Points 4 7 (curve 1) 1 unram := actual (.inr rfl) (by decide +kernel)
  have hb : Points 4 7 (curve 1) 3 other := actual (.inr rfl) (by decide +kernel)
  refine ⟨ha,hb,?_⟩
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (rowSpace 8 unram.rows) (rowSpace 8 other.rows)
  have h₁ : bounded 8 (unram.rows ++ other.rows) = true := by decide +kernel
  have h₂ : rank (unram.rows ++ other.rows) = 5 := by decide +kernel
  rw [← union_space,← rank_span _ _ (bounded_spec.mp h₁),h₂,
    show finrank 𝔹 (rowSpace 8 unram.rows) = 4 from ha.2.2.2,
    show finrank 𝔹 (rowSpace 8 other.rows) = 4 from hb.2.2.2] at h
  omega

end TwistCompatibility.Genus2.Local.Trees.FourCollision

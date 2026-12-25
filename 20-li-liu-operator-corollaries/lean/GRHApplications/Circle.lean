module

public import GRHPillars.ArCentre

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApplications
noncomputable section
open GRHPillars Finset

def block (N : ℕ) := Icc N (6*N)

def linearSum (N : ℕ) (β : ℝ) : ℂ := ∑ n ∈ block N, phase (n * β)

def model (N q a : ℕ) (α : ℝ) : ℂ := centre q a * linearSum N (α - (a:ℝ)/q)

def residues (q : ℕ) := (range q).filter (fun a => a.Coprime q)

def modelSquare (N : ℕ) (α : ℝ) : ℂ :=
  ∑ q ∈ Icc 1 (Nat.sqrt N), ∑ a ∈ residues q, model N q a α ^ 2

def modelMass (N : ℕ) (α : ℝ) : ℝ :=
  ∑ q ∈ Icc 1 (Nat.sqrt N), ∑ a ∈ residues q, ‖model N q a α‖ ^ 2

def primeSum (N : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ block N, (if n.Prime then (Real.log n : ℂ) else 0) * phase (n * α)

end
end GRHApplications

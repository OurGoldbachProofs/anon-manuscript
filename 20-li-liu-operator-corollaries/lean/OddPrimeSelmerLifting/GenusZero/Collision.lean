import OddPrimeSelmerLifting.GenusZero.Ratio
import OddPrimeSelmerLifting.Witnesses

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddPrimeSelmerLifting.GenusZero

namespace Ray

/-- The second coordinate of a unit in the integral basis, reduced
modulo two. At an inert binary place the nonzero residue is a cube
exactly when this coordinate vanishes. -/
def unitRow (b : ℕ) : ℕ := b%2
def pell (p a b : ℕ) := (2*a+b)^2+4 = p*b^2

theorem units :
    pell 29 2 1 ∧ pell 101 9 2 ∧ pell 6653 22250133 552346 ∧
    pell 17021 1378249321059278358100720029 21291531502228037872658057 ∧
    unitRow 1 = 1 ∧ unitRow 2 = 0 ∧ unitRow 552346 = 0 ∧
    unitRow 21291531502228037872658057 = 1 := by
  unfold pell unitRow
  decide

def Data (b c d f : ℕ) : Prop :=
  d+unitRow b = 1 ∧ (c : ℤ)-d = 0 ∧ CasselsTate c d 0 0 0 f

theorem dimension {b c d f : ℕ} (h : Data b c d f) :
    c = d ∧ d = 1-unitRow b ∧ f = 2*(1-unitRow b) := by
  obtain ⟨a,t,ct⟩ := h
  have := full_small ct (by omega)
  omega

theorem no_factor {D : Type} {x y : D} (eq : x = y)
    {b b' c c' d d' f f' : ℕ} (h : Data b c d f) (k : Data b' c' d' f')
    (diff : unitRow b ≠ unitRow b') :
    ¬ ∃ F : D → ℕ, F x = f ∧ F y = f' := by
  rintro ⟨F,r,s⟩
  have hx := dimension h
  have hy := dimension k
  rw [eq,s] at r
  unfold unitRow at *
  omega

theorem class_group_lower {a b c d f : ℕ}
    (row : d+a = 1+b) (localBound : a ≤ 1) (tau : (c : ℤ)-d = 0)
    (ct : CasselsTate c d 0 0 0 f) :
    b ≤ d ∧ d ≤ b+1 ∧ b ≤ f ∧ (f = 0 ↔ b = 0 ∧ a = 1) := by
  obtain ⟨_,_,_⟩ := ct
  omega

theorem four_walls {c d f : ℕ} {v : ℤ}
    (sample : v = 3 ∨ v = 4 ∨ v = 5)
    (index : (c : ℤ)-d = v) (ct : CasselsTate c d 0 0 0 f) :
    3 ≤ c ∧ 3 ≤ f := by
  obtain ⟨_,_,_⟩ := ct
  omega

end Ray

end OddPrimeSelmerLifting.GenusZero

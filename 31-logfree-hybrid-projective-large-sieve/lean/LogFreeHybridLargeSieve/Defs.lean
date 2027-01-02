import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Data.Nat.Size
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace LogFreeHybridLargeSieve

scoped instance complexRoots (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity ℂ n :=
  ⟨⟨_, Complex.isPrimitiveRoot_exp n (NeZero.ne n)⟩, inferInstance⟩

def entry (q D : ℕ) : ℤ :=
  ∑ d ∈ (q.gcd D).divisors, ArithmeticFunction.moebius (q / d) * (d.totient : ℤ)

def gram (s : Finset ℕ) (l scale y z : ℝ) (D : ℤ) : ℝ :=
  l * Real.sinc ((y-z)*l/2) / scale * ∑ q ∈ s, (entry q D.natAbs : ℝ)

variable {ι : Type} [Fintype ι]

def window (T : ℝ) (y w : ι → ℝ) (z : ℝ) : ℝ :=
  ∑ i, (Set.Icc (y i - 1/(2*T)) (y i + 1/(2*T))).indicator (fun _ => w i) z

def energy (x : ι → ℂ) := ∑ i, ‖x i‖ ^ 2

def corr (f x : ι → ℂ) := ∑ i, star (f i) * x i

def U (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | j+2 => q * U q (j+1) + U q j

def B (k : ℕ) := 2^(2*k) - 1 - 4*k
def Bp (k : ℕ) := (k-1)^2
end LogFreeHybridLargeSieve

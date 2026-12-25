module

public import ShortArcZeroDensity.Band

@[expose] public section
namespace ShortArcZeroDensity

/-- b is the index of its residue in (1,3,5,7), d = -ell = 5 mod 8. -/
def localSet (odd : Bool) (b : Fin 4) : List Nat :=
  match b.val with
  | 0 => if odd then [0,1,18,19,44,45,62,63] else [0,8,18,26,37,45,55,63]
  | 1 => [0,9,18,27,36,45,54,63]
  | 2 => [0,10,18,24,36,46,54,60]
  | _ => if odd then [0,9,18,27,38,47,52,61] else [0,2,9,11,16,18,25,27]

def symTwo (a : Fin 4) : Bool := a.val == 1 || a.val == 2

def oldCode (g : Fin 4) (sign i j : Bool) : Nat :=
  (if sign then 3 else 0) ^^^ (if i then 4 else 0) ^^^
    (if j then g.val + 32 else 0)

/-- In the kernel of the a-valuations, the remaining 2-adic test
annihilates both powers of two and the free real sign. -/
theorem kernel_vanish :
    ∀ (odd : Bool) (b g : Fin 4) (sign i j : Bool),
      symTwo g = symTwo b →
      oldCode g sign i j ∈ localSet odd b →
      sign = false ∧ i = false ∧ j = false := by
  decide +kernel

/-- Corrected parity from the two local factors. The argument b encodes
the right summand modulo 8. -/
def correction (b : Fin 4) : ℤ :=
  (if b.val == 1 then -1 else 1) * (if b.val % 2 == 1 then -1 else 1)

theorem root_correction :
    ∀ b : Fin 4, correction b = (if b.val = 3 then -1 else 1) := by
  decide +kernel

/-- An arbitrary table of weights, including a short-twist statistic. -/
theorem weighted_detector {ι : Type*} (s : Finset ι) (L F : ι → ℝ) (h : ∀ i ∈ s, L i ^ 2 = 1) :
    (∑ i ∈ s, (1+L i)*F i*L i) - (∑ i ∈ s, F i*L i) = ∑ i ∈ s, F i := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i hi
  calc
    _ = F i * L i ^ 2 := by ring
    _ = F i := by rw [h i hi, mul_one]

#print axioms kernel_vanish
#print axioms root_correction
#print axioms weighted_detector
end ShortArcZeroDensity

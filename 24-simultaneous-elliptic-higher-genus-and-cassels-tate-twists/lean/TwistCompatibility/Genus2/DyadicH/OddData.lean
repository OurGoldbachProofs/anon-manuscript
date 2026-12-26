import TwistCompatibility.Genus2.DyadicH.SixBasis

noncomputable section
namespace TwistCompatibility.Genus2.DyadicH.OddDisk
open Elliptic.DyadicPadic
local notation "𝔽" => ZMod 2
local notation "R" => ZMod 8

def unit (u : R) : Cl2 := (0,bits u)
def digit (k : ℕ) (u : R) : Cl2 := (k,bits u)

def torsion (D A B H : Cl2) : Fin 4 → Five :=
  ![![A+B+twoClass, D+negClass+A, D+negClass+H, D+negClass+B, D+negClass+twoClass+H],
    ![D+A,A+B+twoClass+negClass,D+negClass,D+negClass+twoClass,D+negClass+B],
    ![D+H,D,0,D+negClass,D+negClass+H],
    ![D+B,D+twoClass,D,A+B+twoClass+negClass,D+negClass+A]]

def roots (k : ℕ) (u : R) (D : Cl2) : Fin 4 → Five :=
  torsion D (digit k u) (digit 1 (1+2^(k-1)*u)) (unit (1+2^k*u))

def oddPart (D : Cl2) : ℕ := 1+2*D.2.1.val+4*D.2.2.val

def farDigit (D : Cl2) (a : R) : Cl2 :=
  D + (D.1,bits (oddPart D - denominator D*a))

def distant (D : Cl2) : Five :=
  ![farDigit D (-1),farDigit D (-1),farDigit D 0,farDigit D 1,farDigit D 1]

def raw (k m : ℕ) (u w : R) : Five :=
  ![digit 1 (1+2^(m-1)*w+2^(k-1)*u),digit 1 (1+2^(m-1)*w),
    unit (1+2^m*w),digit m w,digit (min m k) (2^(m-min m k)*w - 2^(k-min m k)*u)]

def localRow (k m : ℕ) (u w : R) (D : Cl2) (s : Bool) : Five :=
  fun i => if s then D+negClass+raw k m u w i.rev else D+raw k m u w i

/-- A deep sample and a second one on a neighboring level. -/
def inner (k : ℕ) (u : R) (D : Cl2) : R :=
  let q : R := oddPart D
  if k = 2 then (3*u-2)*q else ((if k = 3 then 0 else 4)-u)*q

def depth (k : ℕ) (D : Cl2) : ℕ :=
  if D.1 ≠ 0 then k+1 else if k = 2 then k+2
  else if D.2.1 ≠ D.2.2 ∨ k%2 = 1 then k-1 else if k = 4 then k-2 else k-3

def negative (k : ℕ) (D : Cl2) : Bool :=
  if D.1 ≠ 0 ∨ k = 2 then false else if D.2.1 ≠ D.2.2 then decide (D.2.2 = 1)
    else decide ((k%2 : 𝔽) ≠ D.2.1)

def sample (k : ℕ) (u : R) (D : Cl2) : R :=
  let q : R := oddPart D
  if D.1 ≠ 0 then
    let a := if u.val % 4 = 1 then q else -q
    if k = 2 then a + (if u = 1 ∨ u = 7 then 6 else 2)
    else -a + (if u = 1 ∨ u = 3 then 2 else 6) + (if k = 3 then 4 else 0)
  else if k = 2 then inner k u D
  else if D.2.1 ≠ D.2.2 then (if u.val % 4 = 1 then 3 else 1)
  else if k%2 = 0 ∨ u.val % 4 = 1 then 1 else 3

def secondary (k : ℕ) (u : R) (D : Cl2) := localRow k (k+2) u (inner k u D) D false
def primary (k : ℕ) (u : R) (D : Cl2) :=
  localRow k (depth k D) u (sample k u D) D (negative k D)

def special (k : ℕ) (D : Cl2) : Prop := 3 ≤ k ∧ D.1 = 0 ∧ D.2.1 = D.2.2

instance (k : ℕ) (D : Cl2) : Decidable (special k D) := by unfold special; infer_instance

def basis (k : ℕ) (u : R) (D : Cl2) : Fin 6 → Five :=
  let v := roots k u D
  ![v 0,
    if special k D ∧ 4 ≤ k ∧ D.2.1 = 0 then distant D else v 1,
    if special k D ∧ 4 ≤ k ∧ D.2.1 = 1 then distant D else v 2,
    v 3,if special k D then secondary k u D else distant D,primary k u D]

def trace (z : Five) := z 0 + z 1 + z 2 + z 3 + z 4

theorem trace_eq (z : Five) : trace z = ∑ i, z i := by
  simp [trace,Fin.sum_univ_succ,add_assoc]

theorem sample_spec (k : Fin 7) (u : R) (D : Cl2) (hu : u.val % 2 = 1) :
    let n := k.val+2
    (sample n u D).val%2 = 1 ∧ 2 ≤ depth n D ∧ depth n D ≠ n ∧
      (7 ≤ n → 4 ≤ depth n D) ∧ trace (primary n u D) = 0 ∧
      (special n D → (inner n u D).val%2 = 1 ∧ trace (secondary n u D) = 0) := by
  revert k u D
  decide +kernel

end TwistCompatibility.Genus2.DyadicH.OddDisk

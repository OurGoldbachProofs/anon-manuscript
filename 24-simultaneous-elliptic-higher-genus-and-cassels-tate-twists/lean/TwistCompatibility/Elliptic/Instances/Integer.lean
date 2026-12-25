import TwistCompatibility.Elliptic.DescentProof
import TwistCompatibility.Elliptic.Arithmetic

noncomputable section
namespace TwistCompatibility.Elliptic.Descent
open Module
open TwistCompatibility.Genus2.Curves (matrix)

/-- For an odd argument the low two label bits encode the signed residue
modulo eight. The high bit is its real sign. -/
def actualLabel (d : ℤ) : ℕ := (if d < 0 then 4 else 0) + (d % 8).toNat / 2

theorem label_mem (d : ℤ) : actualLabel d ∈ labels := by
  rw [labels,List.mem_range,actualLabel]
  split <;> omega

theorem signed_residue {d : ℤ} (h : d % 2 = 1) :
    (actualLabel d < 4 ↔ 0 < d) ∧ 2*(actualLabel d % 4)+1 = (d % 8).toNat := by
  unfold actualLabel
  split <;> omega

/-- Only the symbols +1 and -1 occur at units. The zero-symbol case
must be treated using the original ramified model. -/
def symbolDigit (a : ℤ) (p : ℕ) : ℕ := if jacobiSym a p = 1 then 0 else 1

def word (d : ℤ) : List ℕ → ℕ
  | [] => 0
  | p :: ps => symbolDigit d p + 2*word d ps

theorem word_lt (d : ℤ) (ps : List ℕ) : word d ps < 2^ps.length := by
  induction ps with
  | nil => simp [word]
  | cons p ps ih =>
    rw [word,List.length_cons,pow_succ]
    unfold symbolDigit
    split <;> omega

theorem word_mem (c : Curve) (d : ℤ) : word d c.ps ∈ choices c :=
  List.mem_range.mpr (word_lt _ _)

theorem word_append (d : ℤ) (ps more : List ℕ) :
    word d (ps ++ more) = word d ps + 2^ps.length * word d more := by
  induction ps with
  | nil => simp [word]
  | cons p ps ih => rw [List.cons_append,word,ih,word,List.length_cons,pow_succ];ring

theorem word_prefix (d : ℤ) (ps more : List ℕ) :
    word d (ps ++ more) % 2^ps.length = word d ps := by
  rw [word_append,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (word_lt _ _)]

theorem word_bit (d : ℤ) (ps : List ℕ) (i : ℕ) (hi : i < ps.length) :
    (word d ps).testBit i = decide (jacobiSym d ps[i] ≠ 1) := by
  induction ps generalizing i with
  | nil => simp at hi
  | cons p ps ih =>
    cases i with
    | zero =>
      rw [word,Nat.testBit_zero,List.getElem_cons_zero]
      unfold symbolDigit
      split <;> simp_all
    | succ i =>
      rw [Nat.testBit_succ,word,List.getElem_cons_succ]
      have hd : (symbolDigit d p + 2 * word d ps) / 2 = word d ps := by
        unfold symbolDigit
        split <;> omega
      rw [hd]
      exact ih _ _

theorem word_zeroes (d : ℤ) (ps : List ℕ) :
    zeroCount ps.length (word d ps) = (ps.filter fun p => jacobiSym d p = 1).length := by
  induction ps with
  | nil => simp [zeroCount]
  | cons p ps ih =>
    rw [zeroCount,List.length_cons,List.range_succ_eq_map]
    have hd : (word d (p::ps)) / 2 = word d ps := by
      rw [word,symbolDigit]
      split <;> omega
    simp only [List.filter_cons,List.filter_map,Function.comp_def,Nat.testBit_succ,hd]
    rw [word_bit d _ 0 (by simp),List.getElem_cons_zero]
    unfold zeroCount at ih
    by_cases hp : jacobiSym d p = 1 <;> simp [hp,ih]

def countSquares (ps : List ℕ) (d : ℤ) :=
  (ps.filter fun p => jacobiSym d p = 1).length

theorem count_prefix (d : ℤ) (ps more : List ℕ) :
    zeroCount ps.length (word d (ps ++ more)) = countSquares ps d := by
  rw [zeroCount_congr ((word_prefix d ps more).trans (Nat.mod_eq_of_lt (word_lt d ps)).symm)]
  exact word_zeroes _ _

def oldNullity (c : Curve) (d : ℤ) :=
  finrank F (solutions c (actualLabel d) (word d c.ps))

def constrained (c : Curve) (d : ℤ) (Q : Extra c) :=
  retained c (actualLabel d) (word d c.ps) Q

theorem shared_bound (d : ℤ) :
    2*countSquares shared d ≤ oldNullity starA d ∧
    2*(3-countSquares shared d) ≤ oldNullity starB d + 2 ∧
    2 ≤ max (oldNullity starA d) (oldNullity starB d) := by
  have h : word d starA.ps % 2^3 = word d starB.ps % 2^3 :=
    (word_prefix d shared [1091137]).trans (word_prefix d shared [41,17458183]).symm
  have hh := shared_star (label_mem d) (word_mem starA d) (word_mem starB d) h
  rw [show zeroCount 3 (word d starA.ps) = countSquares shared d
    from count_prefix d shared [1091137]] at hh
  exact hh

theorem extra_bound (d : ℤ) (Q : Extra pairA) (R : Extra pairB) :
    2*countSquares pairSupport d ≤ constrained pairA d Q + 2 ∧
    2*(4-countSquares pairSupport d) ≤ constrained pairB d R + 4 ∧
    2 ≤ max (constrained pairA d Q) (constrained pairB d R) := by
  have h : word d pairA.ps % 2^4 = word d pairB.ps % 2^4 :=
    (Nat.mod_eq_of_lt (word_lt d pairSupport)).trans (word_prefix d pairSupport [313]).symm
  have hh := two_prime_bound (label_mem d) (word_mem pairA d) (word_mem pairB d) h Q R
  rw [show zeroCount 4 (word d pairA.ps) = countSquares pairSupport d
    from word_zeroes d pairSupport] at hh
  exact hh

theorem no_common_integer (d : ℤ) : ¬ ∀ c ∈ examples, oldNullity c d ≤ 1 := by
  intro h
  exact sharp_four.1 ⟨_,label_mem d,fun c hc => ⟨_,word_mem c d,h c hc⟩⟩

end TwistCompatibility.Elliptic.Descent

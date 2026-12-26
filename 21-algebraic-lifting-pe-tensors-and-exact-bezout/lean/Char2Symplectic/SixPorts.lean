import Char2Symplectic.Rooted

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Hermitian
open scoped symmDiff

def EvenMoves {ι : Type*} (Q : Set ι → Prop) :=
  ∀ ⦃X Y⦄, Q X → Q Y → ∀ i ∈ X ∆ Y, ∃ j ∈ X ∆ Y, i ≠ j ∧ Q (X ∆ {i,j})

/-- A short inconsistency certificate for the proxy on six ports. -/
theorem sixPortBarrier {Q : Set (Fin 6) → Prop} (h : EvenMoves Q)
    (a : Q {3,4}) (b : Q {1,2,3,5}) (c : Q {0,1,3,5})
    (d : ¬ Q {1,2,3,4}) (e : ¬ Q {2,3})
    (f : ¬ Q {0,1,2,3,4,5}) (g : ¬ Q {0,3,4,5}) (k : ¬ Q {0,2,3,5}) : False := by
  have mid : Q {2,3,4,5} := by
    obtain ⟨j,hj,ne,hit⟩ := h a b 2 (by norm_num [Set.mem_symmDiff])
    fin_cases j <;> norm_num [Set.mem_symmDiff] at hj <;> norm_num at ne
    · apply False.elim
      apply d
      convert hit using 1
      ext i
      fin_cases i <;> norm_num [Set.mem_symmDiff]
    · apply False.elim
      apply e
      convert hit using 1
      ext i
      fin_cases i <;> norm_num [Set.mem_symmDiff]
    · convert hit using 1
      ext i
      fin_cases i <;> norm_num [Set.mem_symmDiff]
  obtain ⟨j,hj,ne,hit⟩ := h mid c 0 (by norm_num [Set.mem_symmDiff])
  fin_cases j <;> norm_num [Set.mem_symmDiff] at hj <;> norm_num at ne
  · apply f
    convert hit using 1
    ext i
    fin_cases i <;> norm_num [Set.mem_symmDiff]
  · apply g
    convert hit using 1
    ext i
    fin_cases i <;> norm_num [Set.mem_symmDiff]
  · apply k
    convert hit using 1
    ext i
    fin_cases i <;> norm_num [Set.mem_symmDiff]

end Char2Symplectic.Hermitian

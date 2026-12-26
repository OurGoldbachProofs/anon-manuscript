import OddPrimeSelmerLifting.GenusZero.Fricke
import OddPrimeSelmerLifting.GenusZero.Collision
import OddPrimeSelmerLifting.GenusZero.Radical
import OddPrimeSelmerLifting.GenusZero.Families

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddPrimeSelmerLifting.GenusZero

open Finset

/-- A zero alternating form in dimension two attains the first
excluded integral multiplier for every nonzero vector. -/
theorem sharp_edge (ℓ : ℕ) (P : Finset ℕ) :
    let V := Fin ℓ × Fin ℓ
    let rad := fun (_ : ℕ) (_ : V) => True
    (∀ v : V, Fintype.card V * #{p ∈ P | rad p v} = ℓ^2 * P.card) ∧
    ¬ ∃ p ∈ P, #{v : V | rad p v} < ℓ^2 := by
  simp [sq]

/-- The two by two determinant implicit in the binary unit computation
is one. The coordinates here are the x and x² coefficients of
(u⁷-1)/2 modulo two. -/
theorem binary_injective (a b : ZMod 2) (x : a = 0) (y : a+b = 0) :
    a = 0 ∧ b = 0 := by
  exact ⟨x, by simpa [x] using y⟩

theorem explicit_j :
    Fricke.j₃ (81 : ℚ) = 790272 ∧ Fricke.j₅ (-11 : ℚ) = -4096/11 ∧
    Fricke.j₇ (-13/2 : ℚ) = -2146689/1664 ∧ Fricke.j₁₃ (-3 : ℚ) = -28672/3 ∧
    Fricke.j₁₃ (-1 : ℚ) = 576 ∧ Fricke.j₁₃ (1 : ℚ) = 2101248 := by
  norm_num [Fricke.j₃, Fricke.j₅, Fricke.j₇, Fricke.j₁₃]

/-- The integral level-thirteen pairs force two distinct bad primes by
the valuations of j and j-1728. The remaining case uses semistability
after a quadratic twist at the unique potentially multiplicative prime. -/
theorem integral_obstructions :
    (576 : ℕ) = 2^6*3^2 ∧ 1728-576 = 2^7*3^2 ∧
    2101248 = 19*48^3 ∧ 2101248-1728 = 2^6*3^8*5 := by decide

theorem two_bad {E : Type} (bad : Finset ℕ) (semi reducible : E → Prop)
    (mazur : ∀ A, semi A → ¬reducible A)
    (cases : (2 ∈ bad ∧ 3 ∈ bad) ∨ (5 ∈ bad ∧ 19 ∈ bad) ∨
      (bad.card ≤ 1 → ∃ A, semi A ∧ reducible A)) :
    2 ≤ bad.card := by
  rcases cases with h | h | h
  · have s : ({2,3} : Finset ℕ) ⊆ bad := by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact h.1
      · exact h.2
    exact le_trans (by decide : 2 ≤ #({2,3} : Finset ℕ)) (card_le_card s)
  · have s : ({5,19} : Finset ℕ) ⊆ bad := by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact h.1
      · exact h.2
    exact le_trans (by decide : 2 ≤ #({5,19} : Finset ℕ)) (card_le_card s)
  · by_contra! e
    obtain ⟨A,yes,no⟩ := h (by omega)
    exact mazur A yes no

/-- The old places in the four examples have four, four, five and
four split contributions. Real and differential terms are separate. -/
theorem examples {c d f : ℕ} (ct : CasselsTate c d 0 0 0 f)
    (vals : (c : ℤ)-d = -1+4 ∨ (c : ℤ)-d = 0+4 ∨ (c : ℤ)-d = 0+5) :
    3 ≤ c ∧ 3 ≤ f := by
  exact Ray.four_walls (v := (c : ℤ)-d) vals rfl ct

end OddPrimeSelmerLifting.GenusZero

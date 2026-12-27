import Mathlib
import DiagonalRamseyBookDescent.DrbSmallSearch

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

/-- Translate an extremal vertex to n and search only its neighbourhood. -/
theorem smallCycleRooted {n k d : ℕ} {b : Bool}
    (hs : smallSearch (smallCycle (n+1) d) b n k
      (smallMask (smallCycle (n+1) d) b n) = true) :
    ¬smallClique (smallPaint (smallCycle (n+1) d)) b (Finset.range (n+1)) (k + 2) := by
  rintro ⟨t,ht,hc,he⟩
  have hn : t.Nonempty := Finset.card_pos.mp (by omega)
  let v := t.max' hn
  have hv : v ∈ t := Finset.max'_mem _ _
  have hvn := Finset.mem_range.mp (ht hv)
  let a := n - v
  have hav : v + a = n := by unfold a; omega
  have bound (x : ℕ) (hx : x ∈ t.erase v) : x + a < n := by
    obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hx
    have : x ≤ v := t.le_max' _ hi
    omega
  refine smallSearchSound _ _ n _ _ ((t.erase v).image (· + a)) hs ?_ ?_ ?_
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    refine ⟨bound x hx, smallMaskTrue _ _ (bound x hx) ?_⟩
    have shift := smallCycleShift (d := d) (n := n+1)
      (show v + a < n+1 by omega) (show x + a < n+1 from (bound x hx).trans (Nat.lt_succ_self _))
    rw [hav] at shift
    rw [shift]
    exact he _ hv _ (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1.symm
  · rw [Finset.card_image_of_injective _ (by intro i j h; simpa using h),
      Finset.card_erase_of_mem hv, hc]
    rfl
  intro i hi j hj hij
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hj
  rw [smallCycleShift ((bound x hx).trans (Nat.lt_succ_self _))
    ((bound y hy).trans (Nat.lt_succ_self _))]
  exact he _ (Finset.mem_erase.mp hx).2 _ (Finset.mem_erase.mp hy).2 (by omega)

theorem smallCycleProof {n k l : ℕ} (d : ℕ)
    (hi : smallForces (n + 2) (k + 2) (l + 2))
    (hr : smallSearch (smallCycle (n+1) d) true n k
      (smallMask (smallCycle (n+1) d) true n) = true)
    (hb : smallSearch (smallCycle (n+1) d) false n l
      (smallMask (smallCycle (n+1) d) false n) = true) :
    smallRamsey (k+2) (l+2) = n + 2 :=
  smallRamseyOfWitness hi (smallPaintSym _) (not_or.mpr
    ⟨smallCycleRooted hr, smallCycleRooted hb⟩)

theorem smallRamsey33 : smallRamsey 3 3 = 6 :=
  smallCycleProof 18 smallUpperThree (by decide +kernel) (by decide +kernel)

theorem smallRamsey34 : smallRamsey 3 4 = 9 :=
  smallCycleProof 146 smallUpper34 (by decide +kernel) (by decide +kernel)

theorem smallRamsey35 : smallRamsey 3 5 = 14 :=
  smallCycleProof 4386 smallUpper35 (by decide +kernel) (by decide +kernel)

theorem smallRamsey44 : smallRamsey 4 4 = 18 :=
  smallCycleProof 107286 smallUpper44 (by decide +kernel) (by decide +kernel)

theorem smallPaleySquare (x : ℕ) (hx : x < 17) :
    (107286 : ℕ).testBit x = true ↔ x ≠ 0 ∧ ∃ j : Fin 17, (j.val^2) % 17 = x := by
  have h : ∀ y : Fin 17, (107286 : ℕ).testBit y.val = true ↔
      y.val ≠ 0 ∧ ∃ j : Fin 17, (j.val^2) % 17 = y.val := by decide +kernel
  exact h ⟨x,hx⟩

theorem smallPaley17 {i j : ℕ} (hi : i < 17) (hj : j < 17) (hne : i ≠ j) :
    smallPaint (smallCycle 17 107286) i j = true ↔
      ∃ t : Fin 17, t.val^2 % 17 = (i + 17 - j) % 17 := by
  have opposite : ∀ x : Fin 17, x.val ≠ 0 →
      (107286 : ℕ).testBit x.val = (107286 : ℕ).testBit (17 - x.val) := by decide +kernel
  have hh : (i + 17 - j) % 17 ≠ 0 := by omega
  have hsq := smallPaleySquare ((i+17-j)%17) (Nat.mod_lt _ (by decide))
  rw [and_iff_right hh] at hsq
  rw [smallCycleRule hi hj, ← hsq]
  rcases lt_or_gt_of_ne hne with h|h
  · rw [max_eq_right h.le, min_eq_left h.le, show (i + 17 - j) % 17 = 17 - (j-i) by omega]
  rw [max_eq_left h.le, min_eq_right h.le, show (i + 17 - j) % 17 = i-j by omega]
  rw [← opposite ⟨i-j,by omega⟩ (by simp; omega)]

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.smallCycleRooted
#print axioms DiagonalRamseyBookDescent.smallCycleProof
#print axioms DiagonalRamseyBookDescent.smallRamsey33
#print axioms DiagonalRamseyBookDescent.smallRamsey34
#print axioms DiagonalRamseyBookDescent.smallRamsey35
#print axioms DiagonalRamseyBookDescent.smallRamsey44
#print axioms DiagonalRamseyBookDescent.smallPaleySquare
#print axioms DiagonalRamseyBookDescent.smallPaley17

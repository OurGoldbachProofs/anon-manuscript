import TwistCompatibility.Genus2.DyadicH.Classification
import TwistCompatibility.Elliptic.DyadicPadic.NormCriterion

noncomputable section
namespace TwistCompatibility.Genus2.DyadicH
open Elliptic.DyadicPadic
open Family (component localization Global places)
open Curves.CurveH (digit columnCode twoIndex)
local notation "𝔽" => ZMod 2

def source (j : ℕ) : ℚ_[2] := if j = 0 then -1 else j

def column (a : Cl2) : Fin 3 → 𝔽 := ![a.2.1,a.2.2,a.1]

theorem project_column (z : Five) (i : Fin 3) (j : Fin 4) :
    project z i j = column (z j.castSucc) i := by
  fin_cases i <;> rfl

theorem component_eq {j : ℕ} (hj : j = 0 ∨ j.Prime) (i : Fin 3) :
    component 2 j i.val = column (cl2 (source j)) i := by
  by_cases hz : j = 0
  · subst j
    rw [source,ite_eq_left rfl,mn]
    revert i
    decide +kernel
  by_cases he : j = 2
  · subst j
    rw [source,ite_eq_right hz,Nat.cast_ofNat,cl_two]
    revert i
    decide +kernel
  have ho : Odd (j : ℤ) := by exact_mod_cast (hj.resolve_left hz).odd_of_ne_two he
  have hv : cl2 (j : ℚ_[2]) = (0,bits ((j : ℤ) : ZMod 8)) := by
    have ht := cl_unit (a := (j : ℤ)) (by rw [map_intCast]; exact cast_odd ho)
    rw [map_intCast,PadicInt.coe_intCast,Int.cast_natCast] at ht
    exact ht
  rw [source,ite_eq_right hz,hv]
  have ht : ∀ a : ZMod 8, ∀ i : Fin 3,
      ((if (a.val/2).testBit i.val then 1 else 0) : 𝔽) = column (0,bits a) i := by
    decide +kernel
  rw [← ht,val_cast]
  simp [component,digit,columnCode,twoIndex,he,hz]

theorem generator_places {L : Finset ℕ} {a : ℤ} {j : ℕ} (hj : j ∈ places L a) :
    j = 0 ∨ j.Prime := by
  simp only [places,Family.oldPlaces,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with (((h|rfl)|h)|h)|h
  · exact Or.inl h
  · exact Or.inr Nat.prime_two
  all_goals exact Or.inr (Nat.mem_primeFactors.mp h).1

theorem localization_eq (L : Finset ℕ) (a : ℤ) (x : Global (places L a)) (i : Fin 3) :
    localization (places L a) 2 x i =
    ∑ j : ↥(places L a), (column (cl2 (source j.val)) i) • x j := by
  change (∑ j : ↥(places L a), component 2 j.val i.val • x j) = _
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [← component_eq (generator_places j.property)]

theorem installed (L : Finset ℕ) (a : ℤ) (H : Family.Primes L) (M : Family.LocalData) :
    Family.PadicH.install H a (PadicGeneral.fill L a (install L a M)) 2 = model L a := by
  have ht : ¬ (2 ∈ L ∧ ¬ 2 ∣ a.natAbs) := fun he => (by decide : 2%4 ≠ 3) (H _ he.1).2
  have hr : ¬ PadicGeneral.Ramifies 2 a := fun h => h.2.1 rfl
  rw [Family.PadicH.install,dite_eq_right ht,PadicGeneral.fill,dite_eq_right hr,install_two]

open scoped Classical in
/-- For representatives of two point-span classes the failed local norm tests
occur an even number of times, also for rows coming from branch points. -/
theorem even_failures {r : Fin 5 → ℚ_[2]} {d : ℚ_[2]} (hr : Function.Injective r)
    (hd : d ≠ 0) (x y : Fin 5 → ℚ_[2]) (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (hz : (fun i => cl2 (x i)) ∈ image r d) (hw : (fun i => cl2 (y i)) ∈ image r d) :
    Even ((Finset.univ.filter fun i => ¬ ∃ a b : ℚ_[2], y i = a^2 - x i*b^2).card) := by
  let P (i : Fin 5) := ¬ ∃ a b : ℚ_[2], y i = a^2 - x i*b^2
  have ht (i : Fin 5) : hilbert2 (cl2 (x i)) (cl2 (y i)) = if P i then 1 else 0 := by
    unfold P
    rw [← norm_iff (hx i) (hy i)]
    split
    · exact (by decide : ∀ a : 𝔽, a ≠ 0 → a = 1) _ ‹_›
    exact not_not.mp ‹_›
  have he := image_orthogonal hr hd hz hw
  simp only [pairing,ht,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at he
  exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ 2).mp he)

end TwistCompatibility.Genus2.DyadicH

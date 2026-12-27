import SerreUniformitySiegelAndNonSplitCartan.SusGPrimeGap
import SerreUniformitySiegelAndNonSplitCartan.SusGPowers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Adelic

open scoped MatrixGroups
open Matrix Matrix.SpecialLinearGroup

variable {ι G : Type*} [Group G] (p : ι → ℕ) [∀ i, Fact (p i).Prime]
    (f : ∀ i, G →* SL(2, ZMod (p i)))

/-- Surjectivity of a chosen coordinate on the common kernel of any smaller coordinates. -/
theorem peelCoordinates (s : Finset ι) (m : ι) (small : ∀ i ∈ s, 5 ≤ p i ∧ p i < p m)
    (surj : Function.Surjective (f m)) (z : SL(2, ZMod (p m))) :
    ∃ y : G, (∀ i ∈ s, f i y = 1) ∧ f m y = z := by
  let size := fun i => Nat.card SL(2, ZMod (p i))
  let N := ⨅ i ∈ s, (f i).ker
  have hn : (p m).Coprime (∏ i ∈ s, size i) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro i hi
    exact earlierCardCoprime (small i hi).1 (small i hi).2
  have ht (g : G) : g ^ (∏ i ∈ s, size i) ∈ N := by
    refine Subgroup.mem_iInf.mpr fun i => Subgroup.mem_iInf.mpr fun hi => ?_
    obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem size hi
    rw [MonoidHom.mem_ker, map_pow, he, pow_mul]
    exact (congrArg (fun v : SL(2, ZMod (p i)) => v ^ e)
      (pow_card_eq_one' (x := f i g))).trans (one_pow e)
  obtain ⟨y, hy, h⟩ := isolatePrime (f m) surj N hn ht z
  exact ⟨y, fun i hi => Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hy i) hi, h⟩

end SerreUniformitySiegelAndNonSplitCartan.Adelic

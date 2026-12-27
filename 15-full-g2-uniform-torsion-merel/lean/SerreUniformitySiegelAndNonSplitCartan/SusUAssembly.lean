import SerreUniformitySiegelAndNonSplitCartan.SusUDerived
import SerreUniformitySiegelAndNonSplitCartan.SusUSupported

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan
open Matrix

/-- The lifts need only be disjoint over the prescribed finite set. They may fail to
commute on the complementary product. -/
theorem assembleSupported (S : Finset Nat.Primes) (H : Subgroup IntegralGroup)
    (g : IntegralGroup) (hs : ∀ p ∈ S, supportedLift H S p (g p)) :
    ∃ h ∈ H, determinant h = 1 ∧ ∀ p ∈ S, h p = g p := by
  suffices ∀ T : Finset Nat.Primes, T ⊆ S →
      ∃ h ∈ H, determinant h = 1 ∧ (∀ p ∈ T, h p = g p) ∧ ∀ p ∈ S, p ∉ T → h p = 1 by
    obtain ⟨h, hh, hd, he, _⟩ := this S (Finset.Subset.refl _)
    exact ⟨h, hh, hd, he⟩
  intro T
  induction T using Finset.induction_on with
  | empty =>
    exact fun _ => ⟨1, H.one_mem, map_one _, by simp, fun _ _ _ => rfl⟩
  | @insert p T hp ih =>
    intro hsub
    have hm := hsub (Finset.mem_insert_self _ _)
    obtain ⟨a, ha, da, ea, sa⟩ := hs p hm
    have hts : T ⊆ S := Finset.Subset.trans (Finset.subset_insert _ _) hsub
    obtain ⟨b, hb, db, eb, sb⟩ := ih hts
    refine ⟨a*b, H.mul_mem ha hb, by rw [map_mul, da, db, one_mul], ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · rw [Pi.mul_apply, ea, sb _ hm hp, mul_one]
      · have hne : q ≠ p := by rintro rfl; contradiction
        rw [Pi.mul_apply, sa _ (hts hq) hne, eb _ hq, one_mul]
    · intro q hq hn
      have hne : q ≠ p := by rintro rfl; exact hn (Finset.mem_insert_self _ _)
      have ht : q ∉ T := fun hqt => hn (Finset.mem_insert_of_mem hqt)
      rw [Pi.mul_apply, sa _ hq hne, sb _ hq ht, one_mul]

/-- Joint openness on a finite set gives determinant-one lifts at twice the level. -/
theorem smallCommutators : LocalCommutators := by
  intro S e he H hl g dg hr
  apply assembleSupported S H g
  intro p hp
  exact tripleCommutator (he p hp) (supportedLift H S p) supportedMul
    (supportedComm hp hl) (g p) (congrFun dg p) (hr p hp)

end SerreUniformitySiegelAndNonSplitCartan

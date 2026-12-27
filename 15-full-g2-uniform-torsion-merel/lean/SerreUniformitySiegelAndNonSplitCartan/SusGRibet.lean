import SerreUniformitySiegelAndNonSplitCartan.SusGPeeling

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Adelic

open scoped MatrixGroups
open Matrix Matrix.SpecialLinearGroup

variable {ι G : Type*} [Group G] (p : ι → ℕ) [∀ i, Fact (p i).Prime]
    (hp : ∀ i, 5 ≤ p i) (inj : Function.Injective p)

include hp inj in
theorem jointLifting (f : ∀ i, G →* SL(2, ZMod (p i)))
    (surj : ∀ i, Function.Surjective (f i)) (s : Finset ι)
    (x : ∀ i, SL(2, ZMod (p i))) : ∃ g, ∀ i ∈ s, f i g = x i := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm, hmax⟩ := s.exists_max_image p hs
      obtain ⟨g, hg⟩ := ih _ (Finset.erase_ssubset hm)
      have smaller : ∀ i ∈ s.erase m, 5 ≤ p i ∧ p i < p m := by
        intro i hi
        obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hi
        exact ⟨hp i, lt_of_le_of_ne (hmax i mem) (inj.ne ne)⟩
      obtain ⟨y, hy, h⟩ := peelCoordinates p f _ m smaller (surj m) ((f m g)⁻¹ * x m)
      refine ⟨g * y, fun i hi => ?_⟩
      by_cases eq : i = m
      · subst i
        rw [map_mul, h, mul_inv_cancel_left]
      · have hi' := Finset.mem_erase.mpr ⟨eq, hi⟩
        rw [map_mul, hy i hi', mul_one, hg i hi']
    · exact ⟨1, fun i hi => (hs ⟨i, hi⟩).elim⟩

include hp inj in
theorem ribetProduct [Finite ι] (H : Subgroup (∀ i, SL(2, ZMod (p i))))
    (surj : ∀ i, Function.Surjective (fun x : H => x.val i)) : H = ⊤ := by
  let := Fintype.ofFinite ι
  apply top_unique
  intro x _
  obtain ⟨y, hy⟩ := jointLifting p hp inj
    (fun i => (Pi.evalMonoidHom _ i).comp H.subtype) surj Finset.univ x
  have eq : y.val = x := funext fun i => hy i (Finset.mem_univ i)
  exact eq ▸ y.property

end SerreUniformitySiegelAndNonSplitCartan.Adelic

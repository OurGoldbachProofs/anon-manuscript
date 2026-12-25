import NumberFieldTwoTorsion.ClassGroup

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace NumberFieldTwoTorsionV2.Single
open NumberFieldTwoTorsion Module LinearMap

variable {B S U V : Type} [AddCommGroup B] [Module Bit B] [AddCommGroup S] [Module Bit S]
    [AddCommGroup U] [Module Bit U] [AddCommGroup V] [Module Bit V]
    [FiniteDimensional Bit B] [FiniteDimensional Bit S]
    

/-- The old and the actual groups have exactly the same strict part.
The local pairing identifies the ramified space with the dual of the unramified one. -/
theorem sandwich [FiniteDimensional Bit U] (old : B →ₗ[Bit] U) (fresh : S →ₗ[Bit] V)
    (strict : ker old ≃ₗ[Bit] ker fresh) (pairing : V ≃ₗ[Bit] Module.Dual Bit U)
    (orth : ∀ x y, pairing (fresh y) (old x) = 0)
    (T : S) (hne : fresh T ≠ 0) (t : ℕ) (ht : finrank Bit U = t) :
    let b := finrank Bit B
    let l := finrank Bit (range old)
    let s := finrank Bit S - 1
    l ≤ b ∧ 1 + l ≤ t ∧ b - l ≤ s ∧ s + 2*l + 1 ≤ b + t := by
  have hstrict := strict.finrank_eq
  have hu := old.finrank_range_add_finrank_ker
  have hv := fresh.finrank_range_add_finrank_ker
  have hp : 0 < finrank Bit (range fresh) := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    exact ⟨⟨fresh T,mem_range_self fresh T⟩,fun h => hne (congrArg Subtype.val h)⟩
  let f := pairing.toLinearMap.domRestrict (range fresh)
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (pairing.injective h)
  have hl : range f ≤ (range old).dualAnnihilator := by
    rintro _ ⟨⟨_,⟨y,rfl⟩⟩,rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    rintro _ ⟨x,rfl⟩
    exact orth x y
  have hd := Submodule.finrank_mono hl
  rw [finrank_range_of_inj hi] at hd
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq (range old)
  dsimp only
  omega

/-- Finite decision rule, including both Frobenius types. -/
theorem criterion (b l s t r : ℕ) (ht : t ≤ 2) (hr : r ≤ 1)
    (hl : l ≤ b) (h1 : 1+l ≤ t) (lo : b-l ≤ s) (up : s+2*l+1 ≤ b+t) :
    (s = r ↔ s%2 = r ∧ (b ≤ r ∨ (t = 2 ∧ b = r+1 ∧ l = 1))) ∧
    (t = 1 → s = b) ∧ (l = 1 → s+1 = b) ∧ (l = 0 → s = b ∨ s = b+1) := by
  omega

/-- A nonzero value on the descended part precludes zero localization. -/
theorem forced (old : B →ₗ[Bit] U) (x : B) (hx : old x ≠ 0) :
    0 < finrank Bit (range old) :=
  Module.finrank_pos_iff_exists_ne_zero.mpr 
    ⟨⟨old x,mem_range_self old x⟩,fun h => hx (congrArg Subtype.val h)⟩

/-- Among 2^h evaluations on a complementary basis, exactly one vanishes. -/
theorem complement_count (h : ℕ) :
    (Finset.univ.filter fun v : Characters h => v ≠ 0).card = 2^h - 1 := by
  classical
  have he : (Finset.univ.filter fun v : Characters h => v ≠ 0) = Finset.univ.erase 0 := by
    ext
    simp
  rw [he, Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp [Characters, Bit, ZMod.card]

theorem at_least_half (h : ℕ) (hp : 0 < h) : 2^h ≤ 2 * (2^h - 1 : ℕ) := by
  have ht := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ h from hp)
  omega

end NumberFieldTwoTorsionV2.Single

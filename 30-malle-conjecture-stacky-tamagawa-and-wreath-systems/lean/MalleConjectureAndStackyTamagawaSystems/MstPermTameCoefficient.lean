import MalleConjectureAndStackyTamagawaSystems.MstPermTameClasses

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {β : Type*} [Fintype β] [DecidableEq β] {H : Subgroup (Equiv.Perm β)}
    {n p : ℕ} [NeZero n] [Fact p.Prime]

theorem cyclicClassRep_surjective (hh : PermTransitive H) (hn : 1 < n) (he : n.minFac = p)
    (y : β) (c : ConjClasses (blockGroup (translationGroup (ZMod n)) H))
    (hc : permClassIndex _ c = n - n / p) :
    ∃ u : (ZMod p)ˣ, ConjClasses.mk (cyclicClassRep H n y u) = c := by
  obtain ⟨g, rfl⟩ := c.exists_rep
  let a : indexLayer (blockGroup (translationGroup (ZMod n)) H) (n - n / p) :=
    ⟨g.val, g.property, hc⟩
  obtain ⟨⟨z, x⟩, hx⟩ := (insertLayer_bijective (cyclic_base_minimum hn he) H).surjective a
  obtain ⟨u, rfl⟩ := (torsionLayer_bijective he).surjective x
  have hx' := congrArg Subtype.val hx
  have hrep : cyclicClassRep H n z u = g := Subtype.ext hx'
  exact ⟨u, ((cyclicClassRep_eq hh hn he y z u u).mpr rfl).trans
    (congrArg ConjClasses.mk hrep)⟩

/-- The leading positive-degree coefficient of the Frobenius-pair mass
for a full cyclic wreath base. The conjugator count cancels the group order. -/
theorem cyclic_base_local_coefficient (hh : PermTransitive H) (hn : 1 < n) (he : n.minFac = p)
    (y : β) (q : ℕ) [Fintype (ConjClasses (blockGroup (translationGroup (ZMod n)) H))] :
    massCoeff q Finset.univ (permClassIndex (blockGroup (translationGroup (ZMod n)) H))
      (n - n / p) = if (q : ZMod p) = 1 then ((p - 1 : ℕ) : ℚ) else 0 := by
  classical
  rw [localCoefficient]
  split
  next hq =>
    have hu : Fintype.card (ZMod p)ˣ = p - 1 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_units, Nat.card_eq_fintype_card, ZMod.card]
    rw [← hu, ← Finset.card_univ]
    congr 1
    symm
    apply Finset.card_bij (fun u _ => ConjClasses.mk (cyclicClassRep H n y u))
    · exact fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        cyclicClassRep_index H he y u, (cyclicClassRep_fixed hh hn he y u q).mpr hq⟩
    · exact fun u _ v _ e => (cyclicClassRep_eq hh hn he y y u v).mp e
    · intro c hc
      obtain ⟨u, hu⟩ := cyclicClassRep_surjective hh hn he y c
        (Finset.mem_filter.mp hc).2.1
      exact ⟨u, Finset.mem_univ _, hu⟩
  next hq =>
    rw [Nat.cast_eq_zero, Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro c hc
    obtain ⟨_, hc, hf⟩ := Finset.mem_filter.mp hc
    obtain ⟨u, rfl⟩ := cyclicClassRep_surjective hh hn he y c hc
    exact hq ((cyclicClassRep_fixed hh hn he y u q).mp hf)

end MalleConjectureAndStackyTamagawaSystems

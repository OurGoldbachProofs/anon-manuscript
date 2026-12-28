import MalleConjectureAndStackyTamagawaSystems.MstPermOrbitReduction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [DecidableEq β]
    {A : Subgroup (Equiv.Perm α)} {H : Subgroup (Equiv.Perm β)} {d : ℕ}

omit [Nonempty α] in
theorem layer_ne_one (hd : IsPermMinimum A d) (x : indexLayer A d) :
    x.val ≠ 1 :=
  (permIndex_pos_iff _).mp (x.property.2.symm ▸ hd.pos)

def insertLayer (H : Subgroup (Equiv.Perm β)) (z : β × indexLayer A d) :
    indexLayer (blockGroup A H) d :=
  ⟨supportedPerm z.1 z.2.val, supportedPerm_mem H _ z.2.property.1,
   (permIndex_oneBlock _ _).trans z.2.property.2⟩

theorem insertLayer_bijective (hd : IsPermMinimum A d) (H : Subgroup (Equiv.Perm β)) :
    Function.Bijective (insertLayer (A := A) (d := d) H) := by
  constructor
  · intro z w e
    have he : supportedPerm z.1 z.2.val = supportedPerm w.1 w.2.val := congrArg Subtype.val e
    obtain ⟨hy, hg⟩ := supportedPerm_unique (layer_ne_one hd z.2) he
    exact Prod.ext hy (Subtype.ext hg)
  · rintro ⟨u, hu⟩
    obtain ⟨y, g, hg, he, rfl⟩ := (hd.wreath_extremal u).mp hu
    exact ⟨(y, ⟨g, hg, he⟩), rfl⟩

noncomputable def blockLayerEquiv (hd : IsPermMinimum A d) (H : Subgroup (Equiv.Perm β)) :
    β × indexLayer A d ≃ indexLayer (blockGroup A H) d :=
  Equiv.ofBijective _ (insertLayer_bijective hd H)

theorem blockLayer_card (hd : IsPermMinimum A d) (H : Subgroup (Equiv.Perm β)) :
    Nat.card (indexLayer (blockGroup A H) d) = Fintype.card β * Nat.card (indexLayer A d) := by
  rw [← Nat.card_congr (blockLayerEquiv hd H), Nat.card_prod, Nat.card_eq_fintype_card]

theorem insertLayer_step (hd : IsPermMinimum A d) (hh : PermTransitive H) (K : ℕ → Prop)
    (x y : β × indexLayer A d) :
    permPowerStep (blockGroup A H) d K (insertLayer H x) (insertLayer H y) ↔
      permPowerStep A d K x.2 y.2 := by
  apply exists_congr
  intro k
  exact and_congr_right' (supported_powerConjugate_iff hh _ _ (layer_ne_one hd x.2) k)

end MalleConjectureAndStackyTamagawaSystems

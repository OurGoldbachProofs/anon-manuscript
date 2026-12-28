import VizingCartesianDominationSystems.VcdSets

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V : Type*} (G : SimpleGraph V)

noncomputable def traceNear (S : Finset V) (x : V) : Finset V :=
  select S (Near G x)

def Limited (k : ℕ) (S : Finset V) : Prop := ∀ x, (traceNear G S x).card ≤ k

def Pack (S : Finset V) : Prop := Limited G 1 S

theorem pack_unique {S : Finset V} (h : Pack G S) {x a b : V} (ha : a ∈ S) (hb : b ∈ S)
    (xa : Near G x a) (xb : Near G x b) : a = b :=
  Finset.card_le_one.mp (h x) a (selected.mpr ⟨ha, xa⟩) b (selected.mpr ⟨hb, xb⟩)

variable [Fintype V]

noncomputable def ball (x : V) : Finset V := traceNear G Finset.univ x

theorem in_ball {x y : V} : y ∈ ball G x ↔ Near G x y := by
  simp [ball, traceNear, selected]

noncomputable def cloud (P : Finset V) : Finset V := select Finset.univ (Hits G P)

noncomputable def missed (P : Finset V) : Finset V := select Finset.univ fun x => ¬ Hits G P x

theorem in_cloud {P : Finset V} {x : V} : x ∈ cloud G P ↔ Hits G P x := by
  simp [cloud, selected]

theorem in_missed {P : Finset V} {x : V} : x ∈ missed G P ↔ ¬ Hits G P x := by
  simp [missed, selected]

theorem extend_cost (P : Finset V) : gamma G ≤ P.card + cost G (missed G P) :=
  supplement G fun _ _ => or_iff_not_imp_left.mpr (in_missed G).mpr

theorem bestLimited (k : ℕ) : ∃ S : Finset V, Limited G k S ∧
    ∀ T, Limited G k T → T.card ≤ S.card := by
  let F := select (Finset.univ : Finset (Finset V)) (Limited G k)
  have he : (∅ : Finset V) ∈ F := by
    refine selected.mpr ⟨Finset.mem_univ _, fun x => ?_⟩
    simp [traceNear, select]
  obtain ⟨S, hs, hb⟩ := Finset.exists_max_image F Finset.card ⟨_, he⟩
  exact ⟨S, (selected.mp hs).2, fun T ht => hb T (selected.mpr ⟨Finset.mem_univ _, ht⟩)⟩

noncomputable def capacity (k : ℕ) : ℕ := (bestLimited G k).choose.card

noncomputable def rho : ℕ := capacity G 1

theorem pack_le {P : Finset V} (h : Pack G P) : P.card ≤ rho G :=
  (bestLimited G 1).choose_spec.2 P h

theorem maximumPack : ∃ S, Pack G S ∧ S.card = rho G :=
  ⟨_, (bestLimited G 1).choose_spec.1, rfl⟩

end VizingCartesianDominationSystems

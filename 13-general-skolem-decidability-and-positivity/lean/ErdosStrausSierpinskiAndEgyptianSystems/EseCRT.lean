module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseCertificates
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese

variable {m q : ℕ}

/-- The CRT pullback of two independent sets of allowed residues. -/
noncomputable def join (co : m.Coprime q) (S : Finset (ZMod m)) (T : Finset (ZMod q)) :
    Finset (ZMod (m*q)) :=
  (S ×ˢ T).map (ZMod.chineseRemainder co).symm.toEquiv.toEmbedding

theorem card_join (co : m.Coprime q) (S : Finset (ZMod m)) (T : Finset (ZMod q)) :
    (join co S T).card = S.card*T.card := by
  rw [join,Finset.card_map,Finset.card_product]

theorem mem_join (co : m.Coprime q) (S : Finset (ZMod m)) (T : Finset (ZMod q)) (n : ℕ) :
    (n : ZMod (m*q)) ∈ join co S T ↔ (n : ZMod m) ∈ S ∧ (n : ZMod q) ∈ T := by
  have eq : ZMod.chineseRemainder co (n : ZMod (m*q)) = ((n : ZMod m),(n : ZMod q)) := by
    rw [map_natCast]
    rfl
  rw [join,Finset.mem_map]
  constructor
  · rintro ⟨x,h,r⟩
    change (ZMod.chineseRemainder co).symm x = _ at r
    rw [← r, RingEquiv.apply_symm_apply] at eq
    subst x
    exact Finset.mem_product.mp h
  intro h
  refine ⟨((n : ZMod m),(n : ZMod q)),Finset.mem_product.mpr h,?_⟩
  change (ZMod.chineseRemainder co).symm ((n : ZMod m),(n : ZMod q)) = _
  rw [← eq,RingEquiv.symm_apply_apply]

noncomputable def keep (q : ℕ) [NeZero q] (F : List ℕ) : Finset (ZMod q) :=
  Finset.univ.filter (fun u => u.val ∉ F)

theorem mem_keep [NeZero q] (F : List ℕ) (n : ℕ) :
    (n : ZMod q) ∈ keep q F ↔ n % q ∉ F := by
  simp [keep,ZMod.val_natCast]

theorem card_keep [NeZero q] (F : List ℕ) (nd : F.Nodup)
    (small : F.all (fun i => i < q) = true) :
    (keep q F).card = q - F.length := by
  let f : ℕ → ZMod q := fun i => i
  have inv : ∀ i ∈ F, (f i).val = i := by
    intro i hi
    exact ZMod.val_natCast_of_lt (of_decide_eq_true (List.all_eq_true.mp small i hi))
  have inj : Set.InjOn f (↑F.toFinset : Set ℕ) := by
    intro i hi j hj e
    rw [← inv i (List.mem_toFinset.mp hi), ← inv j (List.mem_toFinset.mp hj), e]
  have eq : keep q F = Finset.univ \ F.toFinset.image f := by
    ext u
    simp only [keep,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff,
      Finset.mem_image,List.mem_toFinset]
    apply not_congr
    constructor
    · exact fun h => ⟨u.val,h,ZMod.natCast_zmod_val u⟩
    rintro ⟨i,hi,rfl⟩
    rw [inv i hi]
    exact hi
  rw [eq,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
    ZMod.card,Finset.card_image_of_injOn inj,List.toFinset_card_of_nodup nd]

end Ese

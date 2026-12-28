import GraphReconstructionDeckAndAlgebraicSystems.GrdAlgTagIso

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] [DecidableEq V]

theorem algCommonMove (p : Equiv.Perm V) (S : EdgeFamily V) :
    algCommon (edgeMove p S) = algCommon S := by
  have he (x) : (∀ e ∈ edgeMove p S, p x ∈ e) ↔ ∀ e ∈ S, x ∈ e := by
    simp [edgeMove, Sym2.mem_map]
  unfold algCommon
  have hp : (Finset.univ.filter fun x => ∀ e ∈ edgeMove p S, x ∈ e) =
      (Finset.univ.filter fun x => ∀ e ∈ S, x ∈ e).map p.toEmbedding := by
    ext y
    obtain ⟨x,rfl⟩ := p.surjective y
    have hm : p x ∈ (Finset.univ.filter fun x => ∀ e ∈ S, x ∈ e).map p.toEmbedding ↔
        x ∈ Finset.univ.filter fun x => ∀ e ∈ S, x ∈ e := Finset.mem_map' _
    simp only [hm, Finset.mem_filter, he, Finset.mem_univ]
  rw [hp, Finset.card_map]

theorem algCommonOrbit {S T : EdgeFamily V} (h : edgeOrbit S = edgeOrbit T) :
    algCommon S = algCommon T := by
  obtain ⟨p,rfl⟩ := (edgeOrbit_eq S T).mp h
  exact (algCommonMove p S).symm

theorem algCommonOne (S : EdgeFamily V) (h : 1 < S.card) : algCommon S ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have ax := (Finset.mem_filter.mp hx).2
  have ay := (Finset.mem_filter.mp hy).2
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨b,hb,hne⟩ := Finset.exists_mem_ne h a
  exact Classical.byContradiction fun e =>
    hne (Sym2.eq_of_ne_mem e (ax b hb) (ay b hb) (ax a ha) (ay a ha))

theorem algCommonPositive (S : EdgeFamily V) :
    0 < algCommon S ↔ ∃ x, ∀ e ∈ S, x ∈ e := by
  simp [algCommon, Finset.card_pos, Finset.Nonempty]

theorem algCommonSingle (S : EdgeFamily V) (hs : ∀ x, s(x,x) ∉ S) {e : Sym2 V}
    (he : e ∈ S) : algCommon {e} = 2 := by
  induction e using Sym2.ind with
  | _ x y =>
    have hne : x ≠ y := fun h => hs y (h ▸ he)
    have h : (Finset.univ.filter fun a => ∀ b ∈ ({s(x,y)} : EdgeFamily V), a ∈ b) = {x,y} := by
      ext a
      simp [Sym2.mem_iff]
    rw [algCommon, h]
    exact Finset.card_pair hne

end GraphReconstructionDeckAndAlgebraicSystems

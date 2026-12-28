import ErdosHajnalBlockadesAndSixVertexSystems.EhbCModules

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {V : Type} {G : SimpleGraph V} {v : V}

/-- An endpoint with a two-edge path continuing into the old graph. -/
def EndLeaf (H : SimpleGraph V) (x : V) : Prop :=
  ∃ y z, H.Adj x y ∧ H.Adj y z ∧ x ≠ z ∧ ∀ w, H.Adj x w → w = y

def addEnd (H : SimpleGraph V) (x : V) : SimpleGraph (Option V) where
  Adj
    | none, none => False
    | none, some z => z = x
    | some z, none => z = x
    | some z, some w => H.Adj z w
  symm.symm
    | none, none => id
    | some _, none => id
    | none, some _ => id
    | some _, some _ => H.adj_symm
  loopless.irrefl
    | none => id
    | some x => H.loopless.irrefl x

def endInclusion (H : SimpleGraph V) (x : V) : SimpleGraph.Embedding H (addEnd H x) :=
  ⟨⟨some, Option.some_injective _⟩, Iff.rfl⟩

theorem new_end (h : EndLeaf G v) : EndLeaf (addEnd G v) none := by
  obtain ⟨y, _, e, _⟩ := h
  refine ⟨some v, some y, rfl, e, by simp, ?_⟩
  rintro (_|w) hw
  · exact False.elim hw
  · exact congrArg some hw

theorem prime_addEnd (h : IsPrime G) (leaf : EndLeaf G v) : IsPrime (addEnd G v) := by
  obtain ⟨w, z, vw, wz, vz, only⟩ := leaf
  rintro ⟨S, ⟨i, hi, j, hj, ij⟩, ⟨k, hk⟩, modS⟩
  have notall : ∃ t, some t ∉ S := by
    cases k with
    | some k => exact ⟨k, hk⟩
    | none =>
      by_contra! hall
      have q : w = v := (modS none hk (some v) (hall v) (some w) (hall w)).mp rfl
      exact vw.ne q.symm
  have uniq (x : V) (hx : some x ∈ S) (y : V) (hy : some y ∈ S) : x = y := by
    by_contra ne
    exact h ⟨some ⁻¹' S, ⟨x,hx,y,hy,ne⟩, notall,
      fun a ha b hb c hc => modS _ ha _ hb _ hc⟩
  obtain ⟨hn, x, hx⟩ : none ∈ S ∧ ∃ x, some x ∈ S := by
    cases i <;> cases j
    · exact (ij rfl).elim
    · exact ⟨hi, _, hj⟩
    · exact ⟨hj, _, hi⟩
    · exact (ij (congrArg some (uniq _ hi _ hj))).elim
  have twin (a : V) (ha : a ≠ x) : G.Adj a x ↔ a = v :=
    modS (some a) (fun hm => ha (uniq a hm x hx)) _ hx _ hn
  by_cases e : v = x
  · subst x
    exact vw.ne ((twin w vw.ne').mp vw.symm).symm
  obtain rfl := only x ((twin v e).mpr rfl)
  exact vz ((twin z wz.ne').mp wz.symm).symm

end Ehb

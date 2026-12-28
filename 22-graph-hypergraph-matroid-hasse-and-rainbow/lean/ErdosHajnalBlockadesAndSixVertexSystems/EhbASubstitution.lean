import ErdosHajnalBlockadesAndSixVertexSystems.EhbABase

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V W X : Type}

/-- Replace vertex `a` of the outer graph by the entire inner graph.
All inner vertices have the same external neighbourhood. -/
def subst (H : SimpleGraph U) (a : U) (J : SimpleGraph W) :
    SimpleGraph ({u : U // u ≠ a} ⊕ W) where
  Adj
    | .inl u, .inl v => H.Adj u v
    | .inl u, .inr _ => H.Adj u a
    | .inr _, .inl v => H.Adj a v
    | .inr x, .inr y => J.Adj x y
  symm.symm
    | .inl _, .inl _ => H.adj_symm
    | .inl _, .inr _ => H.adj_symm
    | .inr _, .inl _ => H.adj_symm
    | .inr _, .inr _ => J.adj_symm
  loopless.irrefl
    | .inl u => H.loopless.irrefl u
    | .inr x => J.loopless.irrefl x

variable {H : SimpleGraph U} {a : U} {J : SimpleGraph W} {G : SimpleGraph V}

theorem subst_compl (H : SimpleGraph U) (a : U) (J : SimpleGraph W) :
    (subst H a J)ᶜ = subst Hᶜ a Jᶜ := by
  ext x y
  cases x <;> cases y
  · simp [subst, Subtype.ext_iff]
  · rename_i x y
    simp [subst, x.property]
  · rename_i x y
    simp [subst, Ne.symm y.property]
  · simp [subst]

/-- Glue a copy of the outer graph to an induced copy of the inner graph.
The side conditions express disjointness and the prescribed cross-edges. -/
def glueSubst (e : SimpleGraph.Embedding H G) (i : SimpleGraph.Embedding J G)
    (hd : ∀ u, u ≠ a → ∀ w, e u ≠ i w)
    (ha : ∀ u, u ≠ a → ∀ w, G.Adj (e u) (i w) ↔ H.Adj u a) :
    SimpleGraph.Embedding (subst H a J) G where
  toFun := Sum.elim (fun u => e u.val) i
  inj' := by
    rintro (u|x) (v|y) he
    · exact congrArg Sum.inl (Subtype.ext (e.injective he))
    · exact (hd _ u.property _ he).elim
    · exact (hd _ v.property _ he.symm).elim
    · exact congrArg Sum.inr (i.injective he)
  map_rel_iff' := by
    rintro (u|x) (v|y)
    · exact e.map_rel_iff
    · exact ha _ u.property y
    · exact (G.adj_comm _ _).trans ((ha _ v.property x).trans (H.adj_comm _ _))
    · exact i.map_rel_iff

/-- A family of copies sharing a labelled punctured graph admits substitution
whenever its tips contain the desired induced graph. -/
theorem subst_from_tips (a : U) (E : X → SimpleGraph.Embedding H G)
    (x₀ : X) (hfix : ∀ x u, u ≠ a → E x u = E x₀ u)
    (hinj : Function.Injective (fun x => E x a))
    (i : SimpleGraph.Embedding J (G.comap fun x => E x a)) :
    Nonempty (SimpleGraph.Embedding (subst H a J) G) := by
  let p := SimpleGraph.Embedding.comap ⟨fun x => E x a, hinj⟩ G
  refine ⟨glueSubst (E x₀) (i.trans p) ?_ ?_⟩
  · intro u hu w
    change E x₀ u ≠ E (i w) a
    rw [← hfix (i w) u hu]
    exact (E (i w)).injective.ne hu
  · intro u hu w
    change G.Adj (E x₀ u) (E (i w) a) ↔ H.Adj u a
    rw [← hfix (i w) u hu]
    exact (E (i w)).map_rel_iff

end Ehb

import AlgebraicLifting.Intersection.GradedRelations

/-! # Surjectivity of vertex multiplication in large degrees -/
noncomputable section
namespace AlgebraicLifting.Intersection.Graded
open MvPolynomial MixedVolume Finset

variable {β ι γ K : Type} [Fintype β] [Fintype ι] [Fintype γ] [Field K]
    {P : β → MixedVolume.Poly ι} {e : γ → β} {f : γ → MvPolynomial ι K}

/-- A prime meeting the multiprojective open set kills no vertex coordinate. -/
def OpenTorus (hs : ∀ i, f i ∈ MixedVolume.slice K (P (e i)).body) : Prop :=
  ∀ M : Ideal (ring P K), M.IsPrime → equations hs ⊆ M →
    (∀ j, ∃ v : (P j).verts, ray P K j v ∉ M) →
      ∀ j, ∀ v : (P j).verts, ray P K j v ∉ M

theorem vertex_surjective {hs : ∀ i, f i ∈ MixedVolume.slice K (P (e i)).body}
    (h : OpenTorus hs) :
    ∃ a : β →₀ ℕ, ∀ j, ∀ v : (P j).verts, ∀ n ≥ a,
      piece P K (n+step j) ≤ relations P e f (n+step j) ⊔
        (piece P K n).map (LinearMap.mulLeft K (atom K v.val)) := by
  classical
  let I (z : (j : β) × (P j).verts) := Ideal.span (insert (ray P K z.1 z.2) (equations hs))
  have hv (z : (j : β) × (P j).verts) := high_vanishing P (I z) (by
    intro M hM hle hm
    exact h M hM (fun _ hx => hle (Ideal.subset_span (Set.mem_insert_of_mem _ hx))) hm
      z.1 z.2 (hle (Ideal.subset_span (Set.mem_insert _ _))))
  choose a ha using hv
  refine ⟨univ.sup a, fun j v n hn => slice_le ?_⟩
  intro x hx
  exact extract_insert hs (atom_mem K (hull_mem v.property)) n (atom_mem K hx)
    (ha ⟨j,v⟩ _ ((le_sup (f := a) (mem_univ _)).trans (hn.trans le_self_add)) x hx)

end AlgebraicLifting.Intersection.Graded

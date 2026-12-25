import AlgebraicLifting.MixedVolume.VertexModule
import AlgebraicLifting.MixedVolume.RowMaps

/-! # Generic injectivity in high degrees

A Noetherian induction gives finitely many exceptional linear spaces.
For a row with nonzero image and nonzero kernel, split at its image.
If no such row exists, either a vertex acts nontrivially, or the whole
quotient eventually vanishes by vertex subtraction. -/

noncomputable section
namespace AlgebraicLifting.MixedVolume
open MvPolynomial

variable {ι K : Type} [Field K] [Fintype ι]
  {P : ι → Poly ι} {B : Set (ι → ℝ)} {J : Family ι K} {i : ι}

theorem vanish_high (hb : B ⊆ Set.Ici 0)
    (h : ∀ v ∈ (P i).verts, ∀ n, ∀ p ∈ space K P B n, atom K v * p ∈ J (n + step i))
    (n : ι →₀ ℕ) (hn : (P i).verts.card < n i) :
    space K P B n ≤ J n := by
  have ht : (P i).verts.card ≤ (n - step i) i := by
    rw [Finsupp.tsub_apply,step,Finsupp.single_eq_same]
    omega
  rw [← pred_step (Nat.zero_lt_of_lt hn)]
  apply slice_le
  intro x hx
  obtain ⟨v,hv,a,ha,rfl⟩ := cell_peel P hb _ i ht hx
  rw [atom_add,mul_comm]
  exact h v hv _ _ (atom_mem _ ha)

omit [Fintype ι] in
theorem strict_colon {W : Family ι K} (hj : Stable P J) (hle : J ≤ W)
    {u : MvPolynomial ι K} (hu : u ∈ slice K (P i).body) (hf : ¬ FilterRegular W J i u) :
    J < colonRow W J i u := by
  refine lt_of_le_not_ge (fun n p hp => ⟨hle _ hp,hj i u hu n p hp⟩) ?_
  intro he
  exact hf ⟨0,fun n _ p hp hm => he n (mem_colon.mpr ⟨hp,hm⟩)⟩

def Avoidable (P : ι → Poly ι) (B : Set (ι → ℝ)) (J : Family ι K) (i : ι) : Prop :=
  ∃ T : Finset (Submodule K (MvPolynomial ι K)),
    (∀ D ∈ T, ∃ v ∈ (P i).verts, atom K v ∉ D) ∧
    ∀ g ∈ slice K (P i).body, (∀ D ∈ T, g ∉ D) → FilterRegular (space K P B) J i g

theorem generic_row (hc : IsCompact B) (hb : B ⊆ Set.Ici 0)
    (hj : Stable P J) (hle : J ≤ space K P B) (i : ι) : Avoidable P B J i := by
  classical
  let W := space K P B
  have hw := stable_space K P B
  refine graded_induction hc hb (C := fun L => Avoidable P B L i) ?_ hj hle
  intro L hL le ih
  by_cases hex : ∃ u ∈ slice K (P i).body,
      L < addRow W L i u ∧ ¬ FilterRegular W L i u
  · obtain ⟨u,hu,ha,hf⟩ := hex
    have hs : colonRow W L i u ≤ W := fun _ _ hp => hp.1
    obtain ⟨T,hT,hc'⟩ := ih _ (hw.colon hL i u) hs (strict_colon hL le hu hf)
    obtain ⟨U,hU,ha'⟩ := ih _ (hw.extend hL i u) (hw.addRow_le le hu) ha
    refine ⟨T ∪ U,fun D hD => ?_,fun g hg h => ?_⟩
    · exact (Finset.mem_union.mp hD).elim (hT D) (hU D)
    exact regular_extension hw hL hg
      (hc' g hg (fun D hd => h D (Finset.mem_union_left _ hd)))
      (ha' g hg (fun D hd => h D (Finset.mem_union_right _ hd)))
  by_cases hz : ∀ v ∈ (P i).verts, ∀ n, ∀ p ∈ W n, atom K v * p ∈ L (n + step i)
  · exact ⟨∅,by simp,fun _ _ _ =>
      ⟨(P i).verts.card + 1,fun n hn _ hp _ => vanish_high hb hz n hn hp⟩⟩
  push Not at hz
  obtain ⟨v,hv,n,p,hp,hn⟩ := hz
  let D := (L (n + step i)).comap (LinearMap.mulRight K p)
  refine ⟨{D},?_,?_⟩
  · intro E he
    obtain rfl := Finset.mem_singleton.mp he
    exact ⟨v,hv,hn⟩
  intro g hg hd
  by_contra hf
  apply hex
  refine ⟨g,hg,lt_of_le_not_ge (le_addRow W L i g) ?_,hf⟩
  intro eq
  exact hd D (Finset.mem_singleton_self _) (eq _ (mul_mem_addRow hp))

end AlgebraicLifting.MixedVolume

import AlgebraicLifting.Ehrhart.Pulling

/-! A single generic direction induces complementary half-open cells.
The argument uses only finitely many possible optimal supports. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Ehrhart
open Finset Filter Topology
open scoped Pointwise

variable {α : Type} [LinearOrder α] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Maximal simplices indexed by subsets of vertices. -/
def Cells (A : (α → ℝ) →ₗ[ℝ] E) :=
  {s : Finset α // admissible A s ∧ (A.comp (extend s)).range = ⊤}

variable [Fintype α] {A : (α → ℝ) →ₗ[ℝ] E}

instance (A : (α → ℝ) →ₗ[ℝ] E) : Finite (Cells A) := by unfold Cells; infer_instance

def coords (c : Cells A) : E ≃ₗ[ℝ] (c.val → ℝ) :=
  (LinearEquiv.ofBijective (A.comp (extend c.val))
    ⟨c.property.1.injective,LinearMap.range_eq_top.mp c.property.2⟩).symm

theorem coords_symm (c : Cells A) (z : c.val → ℝ) : (coords c).symm z = A (extend c.val z) := rfl

theorem cell_size (c : Cells A) : Fintype.card c.val = Module.finrank ℝ E := by
  rw [← Module.finrank_pi ℝ,← (coords c).finrank_eq]

/-- The sign of the displacement dictates the openness of a facet. -/
def side (v x : ℝ) : Prop := 0 ≤ x ∧ (x = 0 → 0 < v)

def occupies (c : Cells A) (q x : E) : Prop :=
  ∀ i, side (coords c q i) (coords c x i)

theorem side_iff (v x : ℝ) :
    side v x ↔ ∃ᶠ r in 𝓝[>] (0 : ℝ), 0 < x + r * v := by
  constructor
  · rintro ⟨hx,h⟩
    apply Filter.Eventually.frequently
    rcases hx.eq_or_lt with h₀|hp
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact add_pos_of_nonneg_of_pos hx (mul_pos hr (h h₀.symm))
    have hc : Continuous (fun r => x + r * v) := by fun_prop
    exact ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds (show 0 < x + 0 * v by simpa using hp))
  intro h
  have ht : Tendsto (fun r => x + r * v) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    simpa using ((show Continuous (fun r => x + r * v) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine ⟨isClosed_Ici.mem_of_frequently_of_tendsto (h.mono fun _ hr => le_of_lt hr) ht,?_⟩
  rintro rfl
  obtain ⟨r,hp,hr⟩ := (h.and_eventually self_mem_nhdsWithin).exists
  rw [zero_add] at hp
  exact pos_of_mul_pos_right hp (le_of_lt hr)

theorem occupies_iff (c : Cells A) (q x : E) :
    occupies c q x ↔ ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, 0 < coords c (x + r • q) i := by
  simp only [occupies,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,eventually_all]
  refine forall_congr' fun i => ⟨?_,fun h => (side_iff _ _).mpr h.frequently⟩
  rintro ⟨h,h'⟩
  rcases h.eq_or_lt with he | hp
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact add_pos_of_nonneg_of_pos h (mul_pos hr (h' he.symm))
  have hc : Continuous (fun r => coords c x i + r * coords c q i) := by fun_prop
  exact ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
    (lt_mem_nhds (show 0 < coords c x i + 0 * coords c q i by simpa using hp))

theorem occupies.unique {q x : E} {c d : Cells A} (hc : occupies c q x) (hd : occupies d q x) :
    c = d := by
  obtain ⟨r,hu,hv⟩ := (((occupies_iff _ _ _).mp hc).and ((occupies_iff _ _ _).mp hd)).exists
  have he := c.property.1.unique d.property.1 (fun i => (hu i).le) (fun i => (hv i).le)
    (by rw [← coords_symm c,← coords_symm d,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply])
  apply Subtype.ext
  ext i
  rw [← extend_pos_iff _ hu,← extend_pos_iff _ hv,he]

variable [FiniteDimensional ℝ E]

theorem avoid_subspaces {I : Type} [Finite I] (L : I → Submodule ℝ E)
    {S : Set E} (h : (interior S).Nonempty) :
    ∃ q ∈ interior S, ∀ i, q ∈ L i → L i = ⊤ := by
  let T := {i // L i ≠ ⊤}
  have hd : Dense (⋂ i : T, (L i.val : Set E)ᶜ) := by
    apply dense_iInter_of_isOpen
    · exact fun i => (L i.val).isClosed_of_finiteDimensional.isOpen_compl
    intro i
    apply interior_eq_empty_iff_dense_compl.mp
    apply Set.not_nonempty_iff_eq_empty.mp
    intro hi
    exact i.property ((L i.val).eq_top_of_nonempty_interior' hi)
  obtain ⟨_,hs⟩ := h
  obtain ⟨q,hq,hqs⟩ := hd.inter_nhds_nonempty (isOpen_interior.mem_nhds hs)
  exact ⟨q,hqs,fun i hi => by_contra fun hh => (Set.mem_iInter.mp hq ⟨i,hh⟩) hi⟩

def transverse (A : (α → ℝ) →ₗ[ℝ] E) (q : E) : Prop :=
  (∀ s : Finset α, q ∈ (A.comp (extend s)).range → (A.comp (extend s)).range = ⊤) ∧
  ∀ (c : Cells A) (i : c.val), coords c q i ≠ 0

omit [FiniteDimensional ℝ E] in
theorem transverse.neg {q : E} (h : transverse A q) : transverse A (-q) := by
  constructor
  · intro s hs
    exact h.1 s (by simpa using (A.comp (extend s)).range.neg_mem hs)
  intro c i
  simpa only [map_neg,Pi.neg_apply,neg_ne_zero] using h.2 c i

theorem exists_transverse (A : (α → ℝ) →ₗ[ℝ] E) {S : Set E} (h : (interior S).Nonempty) :
    ∃ q ∈ interior S, transverse A q := by
  let L (c : Cells A) (i : c.val) : E →ₗ[ℝ] ℝ :=
    (LinearMap.proj i).comp (coords c).toLinearMap
  let P : (Finset α ⊕ (Σ c : Cells A, c.val)) → Submodule ℝ E :=
    Sum.elim (fun s => (A.comp (extend s)).range) (fun a => (L a.1 a.2).ker)
  obtain ⟨q,hq,hg⟩ := avoid_subspaces P h
  refine ⟨q,hq,fun s => hg (.inl s),?_⟩
  intro c i hz
  have ht : (L c i).ker = ⊤ := hg (.inr ⟨c,i⟩) hz
  have he := LinearMap.ker_eq_top.mp ht
  have he' : L c i ((coords c).symm (fun _ => 1)) = 0 := by rw [he]; rfl
  change coords c ((coords c).symm (fun _ => 1)) i = 0 at he'
  simp at he'

def cone (A : (α → ℝ) →ₗ[ℝ] E) : Set E := {x | ∃ z, 0 ≤ z ∧ A z = x}

omit [FiniteDimensional ℝ E] in
theorem cell_partition (hc : ∀ b, IsCompact {z : α → ℝ | 0 ≤ z ∧ A z = b})
    {q : E} (hg : transverse A q) (x : E) :
    (∃ᶠ r in 𝓝[>] (0 : ℝ), x + r • q ∈ cone A) ↔ ∃ c : Cells A, occupies c q x := by
  constructor
  · intro h
    have h' : ∃ᶠ r in 𝓝[>] (0 : ℝ), ∃ s : Finset α,
        admissible A s ∧ ∃ z : s → ℝ, (∀ i, 0 < z i) ∧ A (extend s z) = x + r • q :=
      h.mono fun _ hr => exists_admissible (hc _) hr
    obtain ⟨s,hs⟩ := frequently_exists.mp h'
    let M := (A.comp (extend s)).range
    have hmem : ∃ᶠ r in 𝓝[>] (0 : ℝ), x + r • q ∈ M :=
      hs.mono fun _ ⟨_,z,_,hz⟩ => ⟨z,hz⟩
    have ht : Tendsto (fun r : ℝ => x + r • q) (𝓝[>] 0) (𝓝 x) := by
      simpa using ((show Continuous (fun r : ℝ => x + r • q) by fun_prop).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have hx : x ∈ M := M.isClosed_of_finiteDimensional.mem_of_frequently_of_tendsto hmem ht
    obtain ⟨r,hr,hpos⟩ := (hmem.and_eventually self_mem_nhdsWithin).exists
    have hq : q ∈ M := (M.smul_mem_iff (ne_of_gt hpos)).mp (by simpa using M.sub_mem hr hx)
    let c : Cells A := ⟨s,hs.exists.choose_spec.1,hg.1 s hq⟩
    refine ⟨c,fun i => (side_iff _ _).mpr ?_⟩
    apply hs.mono
    rintro t ⟨_,z,hz,he⟩
    have he' : coords c (x + t • q) = z := by
      rw [← he,← coords_symm c,LinearEquiv.apply_symm_apply]
    rw [map_add,map_smul] at he'
    exact lt_of_lt_of_eq (hz i) (congrFun he' i).symm
  rintro ⟨c,hc'⟩
  apply Filter.Eventually.frequently
  filter_upwards [(occupies_iff _ _ _).mp hc'] with r hr
  exact ⟨extend _ (coords c (x + r • q)),extend_nonneg _ (fun i => (hr i).le),
    (coords c).symm_apply_apply _⟩

end AlgebraicLifting.Ehrhart

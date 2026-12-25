import TwistCompatibility.Genus2.Local.StarPairs

noncomputable section
namespace TwistCompatibility.Genus2.Local.Star

open Module LinearMap Family
local notation "𝔹" => ZMod 2

def shear (d : Bits) : H →ₗ[𝔹] H :=
  (LinearMap.fst 𝔹 V V + (N d).comp (LinearMap.snd 𝔹 V V)).prod (LinearMap.snd 𝔹 V V)

theorem shear_apply (d : Bits) (x : H) : shear d x = (x.1 + N d x.2, x.2) := rfl

theorem shear_inv (d : Bits) : Function.Involutive (shear d) := by
  intro x
  simp [shear_apply,add_assoc,CharTwo.add_self_eq_zero]

/-- With S the span of the split pairs the space is the shear of S × Sᗮ. -/
def unitSpace (d : Bits) (S : Pairs) : Submodule 𝔹 H :=
  ((pairSpan S).prod (weil.orthogonal (pairSpan S))).map (shear d)

theorem mem_unitSpace (d : Bits) (S : Pairs) (x : H) :
    x ∈ unitSpace d S ↔
      x.1 + N d x.2 ∈ pairSpan S ∧ x.2 ∈ weil.orthogonal (pairSpan S) := by
  change x ∈ unitSpace d S ↔ shear d x ∈ (pairSpan S).prod (weil.orthogonal (pairSpan S))
  constructor
  · rintro ⟨y,hy,rfl⟩
    rwa [shear_inv d y]
  · exact fun h => ⟨_,h,shear_inv d x⟩

theorem unit_dimension (d : Bits) (S : Pairs) : finrank 𝔹 (unitSpace d S) = 4 := by
  rw [unitSpace,← (Submodule.equivMapOfInjective _ (shear_inv d).injective _).finrank_eq,
    (Submodule.prodEquiv _ _).finrank_eq,finrank_prod,dimensionPerp weil_nondegenerate,dim_V]

theorem mem_unit_valuation (d : Bits) (S : Pairs) (x : H) (hx : x ∈ unitSpace d S) :
    ∃ t, combine t = x.1 := by
  obtain ⟨s,_,hs⟩ := ((mem_unitSpace d S x).mp hx).1
  refine ⟨s + (fun i => d i * weil (b i) x.2),?_⟩
  rw [map_add,← N_combine,hs,add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem unit_isotropic (ε : 𝔹) (d : Bits) (S : Pairs) (x : H) (hx : x ∈ unitSpace d S)
    (y : H) (hy : y ∈ unitSpace d S) : oddForm ε x y = 0 := by
  obtain ⟨s,hs⟩ := mem_unit_valuation d S x hx
  obtain ⟨t,ht⟩ := mem_unit_valuation d S y hy
  obtain ⟨h₁,h₂⟩ := (mem_unitSpace d S x).mp hx
  obtain ⟨h₃,h₄⟩ := (mem_unitSpace d S y).mp hy
  have a := LinearMap.BilinForm.mem_orthogonal_iff.mp h₄ _ h₁
  have c := LinearMap.BilinForm.mem_orthogonal_iff.mp h₂ _ h₃
  rw [map_add,LinearMap.add_apply,N_selfAdjoint] at a
  rw [weil_symm,map_add] at c
  rw [oddForm_apply,show weil x.1 y.1 = 0 by rw [← hs,← ht,combine_isotropic]]
  grind

theorem unit_lagrangian (ε : 𝔹) (d : Bits) (S : Pairs) :
    (oddForm ε).orthogonal (unitSpace d S) = unitSpace d S :=
  lagrangian ε (unit_dimension d S) (unit_isotropic ε d S)

/-- Twisting by z flips every splitting bit simultaneously. -/
def splitSet (I : Pairs) (δ : Bits) (z : 𝔹) : Pairs := I.filter (fun i => δ i = z)

def unitL (d : Bits) (I : Pairs) (δ : Bits) (z : 𝔹) : Submodule 𝔹 H :=
  unitSpace d (splitSet I δ z)

theorem binary_cases (z : 𝔹) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem split_union (I : Pairs) (δ : Bits) :
    splitSet I δ 0 ∪ splitSet I δ 1 = I := by
  ext i
  simp [splitSet,← and_or_left,binary_cases]

theorem split_disjoint (I : Pairs) (δ : Bits) :
    Disjoint (splitSet I δ 0) (splitSet I δ 1) := by
  rw [Finset.disjoint_left]
  simp [splitSet]
  grind

def admissible (I : Pairs) (δ : Bits) : Prop := I.card = 3 → ∀ i, δ i = δ 0

theorem uniform_split (I : Pairs) (δ : Bits) (h : ∀ i, δ i = δ 0) (z : 𝔹) :
    splitSet I δ z = if δ 0 = z then I else ∅ := by
  ext i
  by_cases hz : δ 0 = z <;> simp [splitSet,h i,hz]

theorem split_complementary (I : Pairs) (δ : Bits) (h : admissible I δ) :
    Disjoint (pairSpan (splitSet I δ 0)) (pairSpan (splitSet I δ 1)) := by
  apply disjoint_spans (split_disjoint I δ)
  rw [split_union]
  by_cases hc : I.card < 3
  · exact Or.inl hc
  have ht := Finset.card_le_univ I
  rw [Fintype.card_fin] at ht
  have hu := h (by omega)
  rw [uniform_split I δ hu 0,uniform_split I δ hu 1]
  rcases binary_cases (δ 0) with hδ|hδ <;> simp [hδ]

def fixedUnits (I : Pairs) : Submodule 𝔹 H :=
  (⊥ : Submodule 𝔹 V).prod (weil.orthogonal (pairSpan I))

theorem unit_intersection (I : Pairs) (δ d : Bits) (h : admissible I δ)
    (hd : d ∈ supported I) : unitL d I δ 0 ⊓ unitL d I δ 1 = fixedUnits I := by
  ext x
  simp only [Submodule.mem_inf,unitL,mem_unitSpace,fixedUnits,Submodule.mem_prod,
    Submodule.mem_bot,perp_iff]
  constructor
  · rintro ⟨⟨h₀,k₀⟩,⟨h₁,k₁⟩⟩
    have hu : ∀ i ∈ I, weil (b i) x.2 = 0 := by
      rw [← split_union I δ]
      intro i hi
      exact (Finset.mem_union.mp hi).elim (k₀ i) (k₁ i)
    have hv := Submodule.disjoint_def.mp (split_complementary I δ h) _ h₀ h₁
    rw [N_vanishes hd ((perp_iff I _).mpr hu),add_zero] at hv
    exact ⟨hv,hu⟩
  · rintro ⟨hv,hu⟩
    rw [hv,N_vanishes hd ((perp_iff I _).mpr hu),zero_add]
    exact ⟨⟨Submodule.zero_mem _,fun i hi => hu i (Finset.mem_filter.mp hi).1⟩,
      ⟨Submodule.zero_mem _,fun i hi => hu i (Finset.mem_filter.mp hi).1⟩⟩

theorem unit_rank (I : Pairs) (δ d : Bits) (h : admissible I δ) (hd : d ∈ supported I) :
    updateRank (unitL d I δ 0) (unitL d I δ 1) = min I.card 2 := by
  rw [updateRank,unit_intersection I δ d h hd,fixedUnits,(Submodule.prodEquiv _ _).finrank_eq,
    finrank_prod,finrank_bot,zero_add]
  have he := dimensionPerp weil_nondegenerate (pairSpan I)
  rw [dim_pairSpan,dim_V] at he
  omega

end TwistCompatibility.Genus2.Local.Star

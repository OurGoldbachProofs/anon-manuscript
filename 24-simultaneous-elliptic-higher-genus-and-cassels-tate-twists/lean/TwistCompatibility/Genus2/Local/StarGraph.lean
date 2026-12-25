import TwistCompatibility.Genus2.Local.StarCollisions

noncomputable section
namespace TwistCompatibility.Genus2.Local.Star

open Module LinearMap Family
local notation "𝔹" => ZMod 2

/-- Both rows of the root-difference table, before choosing graph coordinates. -/
def torsion (d : Bits) (c : RootData) (t a : 𝔹) : V →ₗ[𝔹] H :=
  (rootMap (valuationLabels d) t).prod (rootMap c a)

theorem torsion_apply (d : Bits) (c : RootData) (t a : 𝔹) (x : V) :
    torsion d c t a x = (t • x + N d x, rootMap c a x) := by
  rw [← root_valuation]
  rfl

theorem torsion_ramified (d : Bits) (c : RootData) (a : 𝔹) (x : V) :
    torsion d c 1 a x = (R d x, rootMap c a x) := by rw [torsion_apply,one_smul,R_apply]

def A (d : Bits) (c : RootData) (a : 𝔹) : V →ₗ[𝔹] V := (rootMap c a).comp (R d)

def ramifiedL (d : Bits) (c : RootData) (a : 𝔹) := LinearMap.range (torsion d c 1 a)

theorem graph_exact (d : Bits) (c : RootData) (a : 𝔹) : ramifiedL d c a = (A d c a).graph := by
  ext p
  rw [mem_graph_iff]
  constructor
  · rintro ⟨x,rfl⟩
    simp [torsion_ramified,A,R_involutive d x]
  · intro h
    refine ⟨R d p.1,?_⟩
    rw [torsion_ramified,R_involutive d p.1]
    exact Prod.ext rfl h.symm

theorem ramified_dimension (d : Bits) (c : RootData) (a : 𝔹) :
    finrank 𝔹 (ramifiedL d c a) = 4 := by
  rw [graph_exact,graph_eq_range_prod,finrank_range_of_inj,dim_V]
  exact fun _ _ h => congrArg Prod.fst h

theorem ramified_isotropic {d : Bits} {c : RootData} {ε : 𝔹} (hc : reversed c ε)
    (h : ∀ i, d i ≠ 0 → collision c i) (a : 𝔹) :
    ∀ x ∈ ramifiedL d c a, ∀ y ∈ ramifiedL d c a, oddForm ε x y = 0 := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  rw [torsion_ramified,torsion_ramified,oddForm_apply]
  change weil (R d x) (rootMap c a y) + weil (rootMap c a x) (R d y) +
    ε * weil (R d x) (R d y) = 0
  rw [R_isometry,R_apply,R_apply,map_add weil,LinearMap.add_apply,map_add,
    paired_cross hc h]
  have hs := root_skew hc a x y
  grind

theorem ramified_lagrangian {d : Bits} {c : RootData} {ε : 𝔹} (hc : reversed c ε)
    (h : ∀ i, d i ≠ 0 → collision c i) (a : 𝔹) :
    (oddForm ε).orthogonal (ramifiedL d c a) = ramifiedL d c a :=
  lagrangian ε (ramified_dimension d c a) (ramified_isotropic hc h a)

theorem delta (d : Bits) (c : RootData) (a : 𝔹) :
    A d c (a + 1) - A d c a = LinearMap.id + N d := by
  apply LinearMap.ext
  intro x
  rw [A,A,S_flip,LinearMap.sub_apply,comp_apply,comp_apply,LinearMap.add_apply,
    add_sub_cancel_left,id_apply]
  rfl

theorem ramified_intersection (d : Bits) (c : RootData) (a : 𝔹) :
    ramifiedL d c a ⊓ ramifiedL d c (a + 1) = ⊥ := by
  rw [graph_exact,graph_exact]
  apply bot_unique
  intro p hp
  rw [Submodule.mem_inf,mem_graph_iff,mem_graph_iff] at hp
  have hz : R d p.1 = 0 := by
    change (LinearMap.id + N d : V →ₗ[𝔹] V) p.1 = 0
    rw [← delta d c a,LinearMap.sub_apply,← hp.1,← hp.2,sub_self]
  have hv := (R_involutive d).injective (hz.trans (R d).map_zero.symm)
  exact Prod.ext hv (by rw [hp.1,hv,map_zero]; rfl)

theorem ramified_rank (d : Bits) (c : RootData) (a : 𝔹) :
    updateRank (ramifiedL d c a) (ramifiedL d c (a + 1)) = 4 := by
  rw [updateRank,ramified_intersection,finrank_bot,Nat.sub_zero]

/-- Any half-dimensional local image containing the branch classes is the graph.
No additional affine-point generators are needed for odd coefficient valuation. -/
theorem ramified_full (d : Bits) (c : RootData) (a : 𝔹) (L : Submodule 𝔹 H)
    (ht : ∀ x, torsion d c 1 a x ∈ L) (hd : finrank 𝔹 L = 4) : L = (A d c a).graph := by
  rw [← graph_exact]
  exact (Submodule.eq_of_le_of_finrank_eq
    (by rintro _ ⟨x,rfl⟩; exact ht x)
    ((ramified_dimension d c a).trans hd.symm)).symm

theorem unit_torsion {I : Pairs} {d : Bits} (hd : d ∈ supported I)
    {c : RootData} {ε : 𝔹} (hc : reversed c ε) (h : ∀ i ∈ I, collision c i)
    (a z : 𝔹) (x : V) : torsion d c 0 (a + z) x ∈ unitL d I (splitting c a) z := by
  rw [torsion_apply,zero_smul,zero_add,unit_equations I d _ z hd]
  refine ⟨fun i => d i * weil (b i) x,?_,(N_combine d x).symm,?_⟩
  · intro i hi
    simp [hd i hi]
  · intro i hi
    have he : splitting c (a+z) i = splitting c a i + z := by unfold splitting; abel
    rw [pair_character hc (h i hi),he]
    exact ⟨fun e => by rw [e,zero_mul],fun e => by rw [e,one_mul]⟩

theorem admissible_splitting {I : Pairs} {c : RootData} {ε : 𝔹} (hc : reversed c ε)
    (h : ∀ i ∈ I, collision c i) (a : 𝔹) : admissible I (splitting c a) := by
  intro hI i
  have hu : I = Finset.univ := (Finset.card_eq_iff_eq_univ I).mp (by simpa using hI)
  have ha : ∀ i, collision c i := fun j => h j (hu ▸ Finset.mem_univ _)
  rw [three_outside_cancel hc ha,three_outside_cancel hc ha]

end TwistCompatibility.Genus2.Local.Star

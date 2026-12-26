import TwistCompatibility.Genus2.Minors.TwoPlaceMinimum
import TwistCompatibility.Genus2.Minors.ScalarExtension

noncomputable section
namespace TwistCompatibility.Genus2.Minors.Combined
open Module Submodule LinearMap Greedy
open scoped Matrix
local notation "𝔹" => ZMod 2
variable {U : Type} [AddCommGroup U] [Module 𝔹 U] [FiniteDimensional 𝔹 U]
  {G : LinearMap.BilinForm 𝔹 U} (P : Pair G)

/-- Dual bases on the quotient by the common intersection. Only values
of the two maps on the orthogonal complement of that intersection matter. -/
structure Chart (r : ℕ) where
  x : U →ₗ[𝔹] Fin r → 𝔹
  y : U →ₗ[𝔹] Fin r → 𝔹
  vertical : ∀ a ∈ G.orthogonal P.common, x a = 0 ↔ a ∈ P.L true
  horizontal : ∀ a ∈ G.orthogonal P.common, y a = 0 ↔ a ∈ P.L false
  lift : ∀ u v, ∃ a ∈ G.orthogonal P.common, x a = u ∧ y a = v
  pair : ∀ a ∈ G.orthogonal P.common, ∀ b ∈ G.orthogonal P.common,
    G a b = x a ⬝ᵥ y b + y a ⬝ᵥ x b

theorem endpoint_perp (nd : G.Nondegenerate) (b : Bool) : G.orthogonal (P.L b) = P.L b := by
  have d := dimensionPerp nd (P.L b)
  have e := P.half b
  exact (Submodule.eq_of_le_of_finrank_eq (P.isotropic b) (by omega)).symm

theorem common_perp (nd : G.Nondegenerate) (sym : G.IsSymm) :
    G.orthogonal P.common = P.L false ⊔ P.L true := by
  have h : G.orthogonal (P.L false ⊔ P.L true) = P.common := by
    rw [perpSup,endpoint_perp P nd,endpoint_perp P nd]; rfl
  rw [← h,LinearMap.BilinForm.orthogonal_orthogonal nd sym.isRefl]

theorem horizontal_map :
    ∃ x : U →ₗ[𝔹] Fin P.rank → 𝔹,
      (∀ a ∈ P.L false ⊔ P.L true, x a = 0 ↔ a ∈ P.L true) ∧
      ∀ u, ∃ a ∈ P.L false, x a = u := by
  let L := P.L true
  let D := (P.L false).map L.mkQ
  have hd : finrank 𝔹 D = finrank 𝔹 (Fin P.rank → 𝔹) := by
    rw [finrank_pi,Fintype.card_fin,Pair.rank,Pair.common]
    exact Nat.eq_sub_of_add_eq (quotientRank (P.L false) L)
  let f := LinearEquiv.ofFinrankEq (R := 𝔹) D (Fin P.rank → 𝔹) hd
  obtain ⟨g,hg⟩ := LinearMap.exists_extend f.toLinearMap
  have val (w : D) : g w.val = f w := LinearMap.congr_fun hg w
  refine ⟨g.comp L.mkQ,?_,?_⟩
  · intro a ha
    have he : L.mkQ a ∈ D := by
      obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp ha
      exact ⟨u,hu,by rw [map_add,show L.mkQ v = 0 from (Submodule.Quotient.mk_eq_zero L).mpr hv,
        add_zero]⟩
    rw [LinearMap.comp_apply, val ⟨_,he⟩,map_eq_zero_iff f f.injective,Subtype.ext_iff]
    exact Submodule.Quotient.mk_eq_zero L
  · intro u
    obtain ⟨a,ha,he⟩ := (f.symm u).property
    exact ⟨a,ha,by rw [LinearMap.comp_apply,he,val,f.apply_symm_apply]⟩

omit [FiniteDimensional 𝔹 U] in
theorem dual_map (x : U →ₗ[𝔹] Fin P.rank → 𝔹)
    (hx : ∀ a ∈ P.L false ⊔ P.L true, x a = 0 ↔ a ∈ P.L true)
    (lift : ∀ u, ∃ a ∈ P.L false, x a = u) :
    ∃ y : U →ₗ[𝔹] Fin P.rank → 𝔹, ∀ a ∈ P.L false, ∀ b ∈ G.orthogonal P.common,
      G a b = x a ⬝ᵥ y b := by
  choose e he ex using fun i : Fin P.rank => lift (Pi.single i 1)
  refine ⟨LinearMap.pi fun i => G (e i),?_⟩
  intro a ha b hb
  let z := ∑ i, x a i • e i
  have h₁ : z ∈ P.L false := Submodule.sum_mem _ fun i _ => (P.L false).smul_mem _ (he i)
  have h₂ : x z = x a := by
    unfold z
    rw [map_sum]
    ext j
    simp [Finset.sum_apply,ex,Pi.single_apply]
  have ht : a - z ∈ P.common := by
    have hl := (P.L false).sub_mem ha h₁
    exact ⟨hl,(hx _ (mem_sup_left hl)).mp (by rw [map_sub,h₂,sub_self])⟩
  have hh := LinearMap.BilinForm.mem_orthogonal_iff.mp hb _ ht
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero] at hh
  rw [hh]
  simp [z,LinearMap.sum_apply,dotProduct]

/-- The chart exists in every rank, including the zero quotient. -/
theorem chart_exists (nd : G.Nondegenerate) (sym : G.IsSymm) : Nonempty (Chart P P.rank) := by
  obtain ⟨x,hx,lx⟩ := horizontal_map P
  obtain ⟨y,hy⟩ := dual_map P x hx lx
  have hor (a) (ha : a ∈ G.orthogonal P.common) : y a = 0 ↔ a ∈ P.L false := by
    constructor
    · intro h
      rw [← endpoint_perp P nd]
      exact LinearMap.BilinForm.mem_orthogonal_iff.mpr fun b hb => by
        rw [hy _ hb a ha,h,dotProduct_zero]
    · intro h
      ext i
      obtain ⟨b,hb,hx'⟩ := lx (Pi.single i 1)
      have e := LinearMap.BilinForm.mem_orthogonal_iff.mp (P.isotropic false h) b hb
      rw [hy _ hb a ha,hx',single_dotProduct,one_mul] at e
      exact e
  have vert (a) (ha : a ∈ G.orthogonal P.common) : x a = 0 ↔ a ∈ P.L true :=
    hx _ ((common_perp P nd sym) ▸ ha)
  have left (a) (ha : a ∈ P.L false) : a ∈ G.orthogonal P.common :=
    (common_perp P nd sym).symm ▸ mem_sup_left ha
  have right (a) (ha : a ∈ P.L true) : a ∈ G.orthogonal P.common :=
    (common_perp P nd sym).symm ▸ mem_sup_right ha
  have kerY : P.L true ⊓ ker y = P.common := by
    ext a
    change a ∈ P.L true ∧ y a = 0 ↔ a ∈ P.L false ∧ a ∈ P.L true
    exact ⟨fun h => ⟨(hor a (right a h.1)).mp h.2,h.1⟩,
      fun h => ⟨h.2,(hor a (right a h.2)).mpr h.1⟩⟩
  have sy : (P.L true).map y = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h := restrictedRank y (P.L true)
    rw [kerY] at h
    have h₀ := P.half false
    have h₁ := P.half true
    rw [finrank_pi,Fintype.card_fin]
    have hr : P.rank = finrank 𝔹 (P.L false) - finrank 𝔹 P.common := rfl
    omega
  refine ⟨x,y,vert,hor,?_,?_⟩
  · intro u v
    obtain ⟨a,ha,rfl⟩ := lx u
    obtain ⟨b,hb,rfl⟩ := (show v ∈ (P.L true).map y by rw [sy]; exact mem_top)
    refine ⟨a+b, (G.orthogonal P.common).add_mem (left a ha) (right b hb),?_,?_⟩
    · rw [map_add,(vert _ (right b hb)).mpr hb,add_zero]
    · rw [map_add,(hor _ (left a ha)).mpr ha,zero_add]
  · intro a ha b hb
    rw [common_perp P nd sym] at ha hb
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp ha
    obtain ⟨w,hw,z,hz,rfl⟩ := mem_sup.mp hb
    have hz' := LinearMap.BilinForm.mem_orthogonal_iff.mp (P.isotropic true hz) v hv
    have hw' := LinearMap.BilinForm.mem_orthogonal_iff.mp (P.isotropic false hw) u hu
    rw [map_add G,LinearMap.add_apply,map_add,map_add,hz',hw',zero_add,add_zero,
      hy u hu z (right z hz),sym.eq v w,hy w hw v (right v hv),dotProduct_comm (x w)]
    rw [map_add,map_add,map_add,map_add,(vert _ (right v hv)).mpr hv,
      (vert _ (right z hz)).mpr hz,(hor _ (left u hu)).mpr hu,(hor _ (left w hw)).mpr hw]
    simp

theorem rank_zero (h : P.rank = 0) (b : Bool) : P.common = P.L b := by
  apply Submodule.eq_of_le_of_finrank_eq (P.le b)
  have hu := finrank_mono (P.le false)
  have h₀ := P.half false
  have h₁ := P.half b
  rw [Pair.rank] at h
  omega

end TwistCompatibility.Genus2.Minors.Combined

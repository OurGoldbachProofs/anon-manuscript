import TwistCompatibility.Genus2.Minors.CombinedLocal

noncomputable section
namespace TwistCompatibility.Genus2.Minors.Combined
open Module Submodule LinearMap Greedy TwistCompatibility.Genus2.Dyadic Dyadic.Factors
open scoped Matrix
local notation "𝔹" => ZMod 2

theorem axes_iff {k : ℕ} {r : Fin k → ℕ} (I : Finset (Fin k)) (x y : Sites r → 𝔹) :
    (x,y) ∈ axes (extract 𝔹 r I) ↔
      ∀ i, if i ∈ I then x ∘ Sigma.mk i = 0 else y ∘ Sigma.mk i = 0 := by
  constructor
  · rintro ⟨hx,z,hz⟩ i
    change (extract 𝔹 r I)ᵀ *ᵥ z = y at hz
    change extract 𝔹 r I *ᵥ x = 0 at hx
    split
    · rename_i hi
      exact funext fun a => (extract_at I x ⟨⟨i,a⟩,hi⟩).symm.trans (congrFun hx _)
    · rename_i hi
      rw [← hz]
      exact funext fun a => embed_off I z i hi a
  · intro h
    refine ⟨?_,fun u => y u.val,?_⟩
    · change extract 𝔹 r I *ᵥ x = 0
      ext u
      rw [extract_at]
      exact congrFun (by simpa only [ite_eq_left u.property] using h u.val.1 :
        x ∘ Sigma.mk u.val.1 = 0) u.val.2
    · change (extract 𝔹 r I)ᵀ *ᵥ (fun u => y u.val) = y
      ext ⟨i,a⟩
      by_cases hi : i ∈ I
      · exact embed_at I (fun u => y u.val) ⟨⟨i,a⟩,hi⟩
      rw [embed_off _ _ _ hi]
      exact (congrFun (by simpa only [ite_eq_right hi] using h i : y ∘ Sigma.mk i = 0) a).symm

namespace Input
variable {V ι : Type} [AddCommGroup V] [Module 𝔹 V] [FiniteDimensional 𝔹 V] [Fintype ι]
    (D : Input V ι)

def odd (i : Fin D.k) : Ambient V (ι ⊕ Fin D.k) →ₗ[𝔹] V × V :=
  (LinearMap.proj (.inr i)).comp ((LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _))

def ζ : Ambient V (ι ⊕ Fin D.k) →ₗ[𝔹] (Sites D.r → 𝔹) × (Sites D.r → 𝔹) :=
  (LinearMap.pi (fun a : Sites D.r => (LinearMap.proj a.2).comp ((D.chart a.1).x.comp
    (D.odd a.1)))).prod
  (LinearMap.pi (fun a : Sites D.r => (LinearMap.proj a.2).comp ((D.chart a.1).y.comp
    (D.odd a.1))))

theorem lift (u v : Sites D.r → 𝔹) :
    ∃ a ∈ D.plane.orthogonal D.forced, D.ζ a = (u,v) := by
  choose w hw hx hy using fun i => (D.chart i).lift (fun j => u ⟨i,j⟩) (fun j => v ⟨i,j⟩)
  refine ⟨(0,0,Sum.elim 0 w), (D.perp_iff _).mpr ⟨D.R.zero_mem,D.Q.space.zero_mem,
    fun i => Submodule.zero_mem _,hw⟩,?_⟩
  exact Prod.ext (funext fun a => congrFun (hx a.1) a.2) (funext fun a => congrFun (hy a.1) a.2)

theorem projected_pair (x y : Ambient V (ι ⊕ Fin D.k))
    (hx : x ∈ D.plane.orthogonal D.forced) (hy : y ∈ D.plane.orthogonal D.forced) :
    D.plane x y = (D.ζ x).1 ⬝ᵥ (D.ζ y).2 + (D.ζ x).2 ⬝ᵥ (D.ζ y).1 := by
  obtain ⟨a,b,p,h⟩ := (D.perp_iff x).mp hx
  obtain ⟨c,d,q,e⟩ := (D.perp_iff y).mp hy
  have hr := LinearMap.BilinForm.mem_orthogonal_iff.mp
    (show y.1 ∈ D.B.orthogonal D.R from D.realPlane.symm ▸ c) _ a
  have hs : pairing D.B x.2.1 y.2.1 = 0 := D.valid.2.2 _ _ _ _ _ _ b d
  have hi : ∑ i : ι, D.G (.inl i) (x.2.2 (.inl i)) (y.2.2 (.inl i)) = 0 :=
    Finset.sum_eq_zero fun i _ => LinearMap.BilinForm.mem_orthogonal_iff.mp
      ((D.P (.inl i)).isotropic _ (q i)) _ (p i)
  rw [plane,total_apply,hr,hs,Fintype.sum_sum_type,hi,zero_add,zero_add,zero_add]
  unfold dotProduct
  rw [Fintype.sum_sigma,Fintype.sum_sigma,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (D.chart i).pair _ (h i) _ (e i)

theorem projected_axis (I : Finset (Fin D.k)) (z : Ambient V (ι ⊕ Fin D.k))
    (h : z ∈ D.plane.orthogonal D.forced) :
    D.ζ z ∈ axes (extract 𝔹 D.r I) ↔ z ∈ localSpace D.R D.Q (selected D.P (D.points I)) := by
  obtain ⟨a,b,p,h'⟩ := (D.perp_iff _).mp h
  rw [← Prod.eta (D.ζ z),axes_iff,localSpace_iff,and_iff_right a,and_iff_right b,Sum.forall,
    and_iff_right (show ∀ i, z.2.2 (.inl i) ∈ selected D.P (D.points I) (.inl i) from p)]
  apply forall_congr'
  intro i
  by_cases hi : i ∈ I
  · rw [ite_eq_left hi,selected,points,Sum.elim_inr,decide_eq_true hi]
    exact (D.chart i).vertical _ (h' i)
  · rw [ite_eq_right hi,selected,points,Sum.elim_inr,decide_eq_false hi]
    exact (D.chart i).horizontal _ (h' i)

theorem projected_zero : D.plane.orthogonal D.forced ⊓ ker D.ζ = D.forced := by
  ext z
  constructor
  · rintro ⟨hz,h⟩
    obtain ⟨a,b,p,h'⟩ := (D.perp_iff _).mp hz
    change D.ζ z = 0 at h
    refine (localSpace_iff _ _ _ _).mpr ⟨a,b,?_⟩
    rintro (i|i)
    · exact p i
    exact ⟨((D.chart i).horizontal _ (h' i)).mp
      (funext fun j => congrFun (congrArg Prod.snd h) ⟨i,j⟩),
      ((D.chart i).vertical _ (h' i)).mp
      (funext fun j => congrFun (congrArg Prod.fst h) ⟨i,j⟩)⟩
  · intro hz
    have hp := (D.forced_le ∅).2 ((D.forced_le ∅).1 hz)
    have h := ((D.perp_iff _).mp hp).2.2.2
    have k := ((localSpace_iff _ _ _ _).mp hz).2.2
    refine ⟨hp,Prod.ext ?_ ?_⟩
    · exact funext fun a => congrFun (((D.chart a.1).vertical _ (h a.1)).mpr (k (.inr a.1)).2) a.2
    · exact funext fun a => congrFun (((D.chart a.1).horizontal _ (h a.1)).mpr (k (.inr a.1)).1) a.2

def W := (D.Γ ⊓ D.plane.orthogonal D.forced).map D.ζ

/-- Self-duality is a consequence of reciprocity, the dimensions,
and the quotient charts. It is not part of the branch input. -/
theorem selfDual : SelfDual D.W := by
  have hp : D.plane.orthogonal (D.Γ ⊓ D.plane.orthogonal D.forced) = D.Γ ⊔ D.forced := by
    have e : D.plane.orthogonal (D.Γ ⊔ D.forced) = D.Γ ⊓ D.plane.orthogonal D.forced := by
      rw [perpSup,D.lagrangian]
    rw [← e,plane,LinearMap.BilinForm.orthogonal_orthogonal
      (total_nd _ _ D.nd D.alt D.ndG D.sym) (total_symm _ _ D.alt D.sym).isRefl]
  intro x y
  constructor
  · rintro ⟨a,⟨ha,hk⟩,h⟩ u v ⟨b,⟨hb,hl⟩,h'⟩
    have e := LinearMap.BilinForm.mem_orthogonal_iff.mp
      (show a ∈ D.plane.orthogonal D.Γ from D.lagrangian.symm ▸ ha) _ hb
    rw [D.projected_pair b a hl hk,h,h'] at e
    exact e
  · intro h
    obtain ⟨a,ha,e⟩ := D.lift x y
    have m : a ∈ D.Γ ⊔ D.forced := by
      rw [← hp]
      apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
      intro b hb
      rw [D.projected_pair b a hb.2 ha,e]
      exact h _ _ ⟨b,hb,rfl⟩
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp m
    have hh : v ∈ D.plane.orthogonal D.forced ⊓ ker D.ζ := D.projected_zero.symm ▸ hv
    rw [map_add,mem_ker.mp hh.2,add_zero] at e
    refine ⟨u,⟨hu,?_⟩,e⟩
    have hu' := (D.plane.orthogonal D.forced).sub_mem ha hh.1
    rw [add_sub_cancel_right] at hu'
    exact hu'

/-- Reimpose the original real, dyadic and odd conditions on global classes. -/
def physical (X : ι ⊕ Fin D.k → Submodule 𝔹 (V × V)) :=
  score (signPlane D.R ⊓ D.Q.space.comap D.ρ) D.π X

theorem score_eq (X : ι ⊕ Fin D.k → Submodule 𝔹 (V × V)) :
    D.physical X = finrank 𝔹 (D.Γ ⊓ localSpace D.R D.Q X : Submodule 𝔹 _) := by
  have he : solution (signPlane D.R ⊓ D.Q.space.comap D.ρ) D.π X =
      (localSpace D.R D.Q X).comap D.loc := by
    ext x
    rw [mem_comap,localSpace_iff,solution,mem_inf,mem_inf,mem_iInf]
    exact and_assoc
  have h := restrictedRank D.loc ((localSpace D.R D.Q X).comap D.loc)
  rw [map_comap_eq,ker_eq_bot.mpr (show Function.Injective D.loc from D.inject),
    inf_bot_eq,finrank_bot,add_zero] at h
  rw [physical,score,he,Γ,h]

def cost (I : Finset (Fin D.k)) := D.physical (selected D.P (D.points I))

def forcedSupport := solution (signPlane D.R) D.π D.common

def c := overlap (subspaceEquiv.symm (D.forcedSupport.map D.ρ)) D.Q +
  finrank 𝔹 (D.forcedSupport ⊓ ker D.ρ : Submodule 𝔹 _)

theorem constant_term : D.physical D.common = D.c := by
  have he : solution (signPlane D.R ⊓ D.Q.space.comap D.ρ) D.π D.common =
      D.forcedSupport ⊓ D.Q.space.comap D.ρ := inf_right_comm _ _ _
  rw [physical,score,he]
  exact local_score D.ρ D.forcedSupport _ D.Q (subspaceEquiv.apply_symm_apply _).symm

theorem reduced_cost (I : Finset (Fin D.k)) :
    D.cost I = D.c + finrank 𝔹 (D.W ⊓ axes (extract 𝔹 D.r I) : Submodule 𝔹 _) := by
  have h : (D.Γ ⊓ D.plane.orthogonal D.forced) ⊓ (axes (extract 𝔹 D.r I)).comap D.ζ =
      D.Γ ⊓ localSpace D.R D.Q (selected D.P (D.points I)) := by
    ext z
    rw [mem_inf,mem_inf,mem_comap,mem_inf,and_assoc]
    exact and_congr_right fun _ => ⟨fun hz => (D.projected_axis _ _ hz.1).mp hz.2,
      fun hz => ⟨(D.forced_le I).2 hz,(D.projected_axis _ _ ((D.forced_le I).2 hz)).mpr hz⟩⟩
  rw [cost,score_eq,← h,impose,inf_assoc,D.projected_zero,← D.constant_term,score_eq,add_comm]
  rfl

/-- The ambient quadratic refinement becomes the ordinary dot product on
the reduced coordinates. It suffices to test the two opposite corners. -/
theorem reduced_quadratic (q : Ambient V (ι ⊕ Fin D.k) → 𝔹)
    (polar : ∀ x y, q (x + y) = q x + q y + D.plane x y)
    (h₀ : ∀ x ∈ localSpace D.R D.Q (selected D.P (D.points ∅)), q x = 0)
    (h₁ : ∀ x ∈ localSpace D.R D.Q (selected D.P (D.points Finset.univ)), q x = 0)
    (z : Ambient V (ι ⊕ Fin D.k)) (hz : z ∈ D.plane.orthogonal D.forced) :
    q z = (D.ζ z).1 ⬝ᵥ (D.ζ z).2 := by
  obtain ⟨a,ha,ea⟩ := D.lift (D.ζ z).1 0
  have hb := (D.plane.orthogonal D.forced).sub_mem hz ha
  have eb : D.ζ (z-a) = (0,(D.ζ z).2) := by rw [map_sub,ea]; ext <;> simp
  have l : q a = 0 := by
    apply h₀
    rw [← D.projected_axis _ _ ha,ea,axes_iff]
    simp
  have r : q (z-a) = 0 := by
    apply h₁
    rw [← D.projected_axis _ _ hb,eb,axes_iff]
    simp
  have e := polar a (z-a)
  rw [add_sub_cancel,l,r,D.projected_pair _ _ ha hb,ea,eb] at e
  simpa using e

end Input
end TwistCompatibility.Genus2.Minors.Combined

import NonSplitAllGenusTwist.Alternating

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NonSplitAllGenusTwist.PT
open Module LinearMap
noncomputable section
variable {E U W : Type} [AddCommGroup E] [Module F E]
  [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W]

/-- Coordinates on the relaxed global group. The old condition is b=0.
The axes are transverse, the local pairing between them is P.
The last field is self-annihilation of the relaxed image on the first axis. -/
structure Chart (a : E →ₗ[F] U) (b : E →ₗ[F] W) (w : ℕ) where
  P : U →ₗ[F] W →ₗ[F] F
  singular : ∀ x, P (a x) (b x) = 0
  half : finrank F (range (a.prod b)) = w
  maximal : ∀ u, (∀ y, P u (b y) = 0) → ∃ z, a z = u ∧ b z = 0

variable {a : E →ₗ[F] U} {b : E →ₗ[F] W} {w : ℕ}

def pulled (C : Chart a b w) : LinearMap.BilinForm F E :=
  { toFun := fun x => (C.P (a x)).comp b
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }

theorem radical (C : Chart a b w) : ker (pulled C) = ker a ⊔ ker b := by
  have sy := symmetry (pulled C) C.singular
  apply le_antisymm
  · intro x hx
    obtain ⟨z,hz,hb⟩ := C.maximal (a x) (fun y => DFunLike.congr_fun (mem_ker.mp hx) y)
    exact Submodule.mem_sup.mpr ⟨x-z,mem_ker.mpr (by rw [map_sub,hz,sub_self]),
      z,mem_ker.mpr hb,sub_add_cancel _ _⟩
  apply sup_le
  · intro x hx
    exact mem_ker.mpr (LinearMap.ext fun y => by
      change C.P (a x) (b y) = 0
      rw [mem_ker.mp hx,map_zero,LinearMap.zero_apply])
  intro x hx
  apply mem_ker.mpr
  ext y
  rw [sy]
  change C.P (a y) (b x) = 0
  rw [mem_ker.mp hx,map_zero]

/-- s,t are the old and new dimensions and r is the old localization rank.
The undetermined term is the rank of an alternating form. -/
structure Law (s t w r : ℕ) : Prop where
  small : r ≤ s
  exactRank : ∃ m e : ℕ, t + r = s + m ∧ w = r + m + 2*e

def locRank (a : E →ₗ[F] U) (b : E →ₗ[F] W) : ℕ :=
  finrank F (range (a.domRestrict (ker b)))

theorem slice [FiniteDimensional F E] (a : E →ₗ[F] U) (b : E →ₗ[F] W) :
    locRank a b + finrank F ↥(ker a ⊓ ker b) = finrank F (ker b) := by
  have h := (a.domRestrict (ker b)).finrank_range_add_finrank_ker
  have he : (ker (a.domRestrict (ker b))).map (ker b).subtype = ker a ⊓ ker b := by
    rw [ker_domRestrict, Submodule.map_comap_eq, Submodule.range_subtype, inf_comm]
  rw [← he, Submodule.finrank_map_subtype_eq]
  exact h

theorem transition [FiniteDimensional F E] (C : Chart a b w) :
    Law (finrank F (ker b)) (finrank F (ker a)) w (locRank a b) := by
  have h := (a.prod b).finrank_range_add_finrank_ker
  rw [C.half, ker_prod] at h
  have hr := slice a b
  have hm := slice b a
  rw [inf_comm] at hm
  have hd := Submodule.finrank_sup_add_finrank_inf_eq (ker a) (ker b)
  obtain ⟨e,he⟩ := even_rank (B := pulled C) C.singular
  have hn := (pulled C).finrank_range_add_finrank_ker
  rw [radical] at hn
  unfold rk at he
  exact ⟨by omega,locRank b a,e,by omega⟩

variable {s t r : ℕ}
theorem bounds (H : Law s t w r) :
    r ≤ w ∧ s ≤ t+r ∧ t+2*r ≤ s+w ∧ t%2 = (s+w)%2 := by
  obtain ⟨_,m,e,he,hf⟩ := H
  omega

theorem zero (H : Law s t 0 r) : t = s := by
  have := bounds H
  omega

theorem full (H : Law s t w w) : t + w = s := by
  have := bounds H
  omega

theorem corank_one (H : Law s t w r) (h : r+1 = w) : t + w = s + 2 := by
  obtain ⟨_,m,e,he,hf⟩ := H
  omega

theorem one (H : Law s t 1 r) : (r = 0 ∧ t = s+1) ∨ (r = 1 ∧ t+1 = s) := by
  have := bounds H
  omega

theorem dichotomy (H : Law s t 1 r) :
    (t = s+1 ↔ r = 0) ∧ (t+1 = s ↔ 0 < r) := by
  have := one H
  omega

theorem moving (s r w : ℕ) (hs : r ≤ s) (hw : r+2 ≤ w) :
    ∃ t u, t ≠ u ∧ Law s t w r ∧ Law s u w r := by
  exact ⟨s+w-2*r,s+w-2*r-2,by omega,⟨hs,w-r,0,by omega⟩,⟨hs,w-r-2,1,by omega⟩⟩

end
end NonSplitAllGenusTwist.PT

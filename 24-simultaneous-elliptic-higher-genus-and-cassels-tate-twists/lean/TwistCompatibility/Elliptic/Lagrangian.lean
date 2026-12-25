import TwistCompatibility.Elliptic.Global

noncomputable section
namespace TwistCompatibility.Elliptic.Restoration
open TwistCompatibility.Upstream.Graph (Data pair)
open Boundary (V F Pair form)
open Module Submodule
variable {k : ℕ} (D : Data F k) (f : Fin k → F)

def localForm (e : F) : LinearMap.BilinForm F Local :=
  LinearMap.mk₂ F (hilbert e)
    (by intros; simp [hilbert,pair]; ring)
    (by intros; simp [hilbert,pair]; ring)
    (by intros; simp [hilbert,pair]; ring)
    (by intros; simp [hilbert,pair]; ring)

def sumForm : LinearMap.BilinForm F (Fin k → Local) :=
  LinearMap.mk₂ F (fun x y => ∑ i, localForm (D.e i) (x i) (y i))
    (by intros; simp [Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum])
    (by intros; simp [Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum])

theorem localNondegenerate : ∀ (e : F) (v : Local),
    (∀ w, hilbert e v w = 0) → v = 0 := by decide +kernel

theorem full : (sumForm D).Nondegenerate := by
  rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot]
  apply eq_bot_iff.mpr
  intro x hx
  change x = 0
  funext i
  apply localNondegenerate (D.e i)
  intro w
  have h := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) (Pi.single i w)
  change (∑ j, localForm (D.e j) (x j) ((Pi.single i w : Fin k → Local) j)) = 0 at h
  rw [Finset.sum_eq_single i, Pi.single_eq_same] at h
  · exact h
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,map_zero]
  · simp

def localization : X k →ₗ[F] Fin k → Local := LinearMap.pi (loc D f)

def check (R : Rules D) : (Fin k → Local) →ₗ[F] Fin k → Pair :=
  LinearMap.pi fun i => (R i).test.comp (LinearMap.proj i)

def compact (R : Rules D) : Submodule F (X k) := sol D f R ⊓ LinearMap.ker (out D f)

theorem compact_inj (R : Rules D) :
    finrank F ((compact D f R).map (localization D f)) = defect D f R := by
  have h := Genus2.restrictedRank (localization D f) (compact D f R)
  have hh : compact D f R ⊓ LinearMap.ker (localization D f) = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    refine out_zero D f x ?_ (LinearMap.mem_ker.mp hx.1.2)
    funext i
    apply (loc_unit _ _ _ _).mp
    exact congrArg Prod.fst (congrFun (LinearMap.mem_ker.mp hx.2) i)
  rw [hh,finrank_bot,add_zero] at h
  exact h

def total (R : Rules D) := LinearMap.range (localization D f) ⊔ LinearMap.ker (check D R)

theorem compact_perp (R : Rules D) :
    (compact D f R).map (localization D f) ≤ (sumForm D).orthogonal (total D f R) := by
  rintro _ ⟨x,hx,rfl⟩
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro y hy
  obtain ⟨_,⟨a,rfl⟩,b,hb,rfl⟩ := Submodule.mem_sup.mp hy
  have h₁ : sumForm D (localization D f a) (localization D f x) = 0 := by
    exact (reciprocity D f a x).trans (by rw [LinearMap.mem_ker.mp hx.2,map_zero])
  have h₂ : sumForm D b (localization D f x) = 0 := by
    change (∑ i, hilbert (D.e i) (b i) (loc D f i x)) = 0
    apply Finset.sum_eq_zero
    intro i _
    exact (R i).iso _ _ (congrFun (LinearMap.mem_ker.mp hb) i) ((sol_iff _ _ _ _).mp hx.1 i)
  rw [map_add,LinearMap.add_apply,h₁,h₂,add_zero]

theorem rankTotal (R : Rules D) :
    finrank F (total D f R) = finrank F (LinearMap.range (equations D f R)) +
      finrank F (LinearMap.ker (check D R)) := by
  have h := Genus2.restrictedRank (check D R) (total D f R)
  have him : (total D f R).map (check D R) = LinearMap.range (equations D f R) := by
    have hz : (LinearMap.ker (check D R)).map (check D R) = ⊥ := by
      apply eq_bot_iff.mpr
      rintro _ ⟨y,hy,rfl⟩
      exact LinearMap.mem_ker.mp hy
    rw [total,Submodule.map_sup,hz,sup_bot_eq,← LinearMap.range_comp]
    rfl
  rw [him, inf_eq_right.mpr (show LinearMap.ker (check D R) ≤ total D f R from le_sup_right)] at h
  exact h.symm

/-- The image has half dimension even when the localization kernel is nonzero. -/
theorem image_four (R : Rules D) : finrank F (image D f R) = 4 := by
  have ho := Submodule.finrank_mono (isotropic D f R)
  rw [LinearMap.BilinForm.finrank_orthogonal Boundary.nonsingular,finrank_pi,Fintype.card_fin] at ho
  have hp := Submodule.finrank_mono (compact_perp D f R)
  rw [compact_inj] at hp
  have hd := Genus2.dimensionPerp (full D) (total D f R)
  rw [rankTotal] at hd
  have ht := (check D R).finrank_range_add_finrank_ker
  have hu := (LinearMap.range (check D R)).finrank_le
  have hr := (equations D f R).finrank_range_add_finrank_ker
  have h := Genus2.restrictedRank (out D f) (sol D f R)
  change finrank F (image D f R) + defect D f R = finrank F (sol D f R) at h
  rw [show LinearMap.ker (equations D f R) = sol D f R from rfl,finrank_prod,
    finrank_prod,finrank_pi,Fintype.card_fin] at hr
  omega

def lagrangian (R : Rules D) : Boundary.Isotropic 4 :=
  ⟨image D f R,image_four D f R,isotropic D f R⟩

end TwistCompatibility.Elliptic.Restoration

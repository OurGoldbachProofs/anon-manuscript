import SelmerDescent.Intervals
import SelmerDescent.Switching
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.NonConstant
open Module LinearMap Intervals
open Switching (Maps det OnLine diagonal_iff det_zero)
noncomputable section

variable {U V : Type} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
local notation "Form" => LinearMap.BilinForm F V
variable (f g : U →ₗ[F] Dual F V)

def view (u : U) : Maps V where
  toFun v := ![f u v, g u v]
  map_add' x y := by funext i; fin_cases i <;> simp
  map_smul' r x := by funext i; fin_cases i <;> simp

lemma separates (span : range f ⊔ range g = ⊤) (v : V)
    (h : ∀ u, view f g u v = 0) : v = 0 := by
  have a : v ∈ (range f ⊔ range g).dualCoannihilator := by
    apply (Submodule.mem_dualCoannihilator _).mpr
    intro z hz
    obtain ⟨_,⟨u,rfl⟩,_,⟨w,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hz
    have hu : f u v = 0 := congrFun (h u) 0
    have hw : g w v = 0 := congrFun (h w) 1
    rw [LinearMap.add_apply,hu,hw,add_zero]
  rw [span, Submodule.dualCoannihilator_top] at a
  exact a

lemma parallel {X : Type} [AddCommGroup X] [Module F X] (p q : Maps X)
    (h : ∀ x, det (p x) (q x) = 0)
    (cross : ∃ x y, det (p x) (p y) ≠ 0) : q = 0 ∨ q = p := by
  by_contra! bad
  obtain ⟨x,y,xy⟩ := cross
  have hp : p ≠ 0 := fun he => xy (by rw [he]; exact (det_zero _ _).mpr (.inl rfl))
  obtain ⟨v,_,a⟩ := (diagonal_iff p q hp bad.1 (Ne.symm bad.2)).mp h
  apply xy
  rw [det_zero]
  rcases (a x).1 with e|e
  · exact .inl e
  exact .inr ((a y).1.imp_right fun b => b.trans e.symm)

lemma pair_det (u : U) (v z : V) :
    det (view f g u v) (view f g u z) = wedge (f u) (g u) v z := rfl

/-- A nonzero direction and the joint spanning condition give a vector
whose common perpendicular for the whole space of directions is a line. -/
theorem separating_vector (span : range f ⊔ range g = ⊤)
    (varies : directions f g ≠ ⊥) :
    ∃ v : V, v ≠ 0 ∧ ∀ z, (∀ u, wedge (f u) (g u) v z = 0) → z = 0 ∨ z = v := by
  have inj (x y : V) (h : ∀ u, view f g u x = view f g u y) : x = y := by
    apply sub_eq_zero.mp
    exact separates f g span _ fun u => by rw [map_sub,h,sub_self]
  have ex : ∃ u x y, wedge (f u) (g u) x y ≠ 0 := by
    by_contra! h
    apply varies
    apply eq_bot_iff.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨u,rfl⟩
    exact LinearMap.ext fun x => LinearMap.ext (h u x)
  obtain ⟨u,x,y,h⟩ := ex
  rw [← pair_det] at h
  by_cases wide : ∃ v a b, det (view f g a v) (view f g b v) ≠ 0
  · obtain ⟨v,a,b,hv⟩ := wide
    refine ⟨v,fun e => hv ((det_zero _ _).mpr (.inl (by rw [e,map_zero]))),?_⟩
    intro z hz
    have hh := parallel (view f.flip g.flip v) (view f.flip g.flip z) hz ⟨a,b,hv⟩
    rcases hh with e|e
    · exact .inl (separates f g span z fun t => DFunLike.congr_fun e t)
    exact .inr (inj z v fun t => DFunLike.congr_fun e t)
  push Not at wide
  have mono : Function.Injective (view f g u) := by
    intro v z e
    apply inj
    intro b
    rcases parallel (view f g u) (view f g b) (fun w => wide w u b) ⟨x,y,h⟩ with d|d
    · rw [d,LinearMap.zero_apply,LinearMap.zero_apply]
    rwa [d]
  refine ⟨x,fun e => h ((det_zero _ _).mpr (.inl (by rw [e,map_zero]))),?_⟩
  intro z hz
  have eq := hz u
  rw [← pair_det,Switching.det_zero] at eq
  rcases eq with e|e|e
  · exact (h ((det_zero _ _).mpr (.inl e))).elim
  · exact .inl (mono (e.trans (map_zero _).symm))
  exact .inr (mono e)

variable [FiniteDimensional F V]

lemma hit (v : V) (hv : ∀ z, (∀ u, wedge (f u) (g u) v z = 0) → z = 0 ∨ z = v)
    (M : Form) (alt : Alt M) : ∃ D ∈ directions f g, v ∈ ker (M+D) := by
  let S := (directions f g).map (applyₗ (M₂ := Dual F V) (R := F) v)
  have mv : M v ∈ S.dualCoannihilator.dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro z hz
    have h (u : U) : wedge (f u) (g u) v z = 0 := by
      apply (Submodule.mem_dualCoannihilator z).mp hz
      exact Submodule.mem_map.mpr ⟨_, Submodule.subset_span ⟨u,rfl⟩,rfl⟩
    rcases hv z h with rfl|rfl
    · exact map_zero _
    exact alt _
  have eq : S.dualCoannihilator.dualAnnihilator = S := by
    refine (Submodule.eq_of_le_of_finrank_eq (Submodule.le_dualCoannihilator_dualAnnihilator S) ?_).symm
    have a := Subspace.finrank_add_finrank_dualCoannihilator_eq S
    have b := Subspace.finrank_add_finrank_dualAnnihilator_eq S.dualCoannihilator
    omega
  rw [eq] at mv
  obtain ⟨D,hD,h⟩ := Submodule.mem_map.mp mv
  change D v = M v at h
  exact ⟨D,hD,mem_ker.mpr (by ext z; rw [LinearMap.add_apply,h,LinearMap.add_apply,twice,LinearMap.zero_apply])⟩

lemma update (M : Form) (hm : Alt M) (a b : Dual F V)
    (h : rk (M+wedge a b) = rk M) (v z : V) (hv : v ∈ ker M) (hz : z ∈ ker M) :
    wedge a b v z = 0 := by
  by_contra ne
  let N := M + wedge a b
  have van (x : V) (hx : x ∈ ker N) (w : V) (hw : w ∈ ker M) : wedge a b x w = 0 := by
    have he : M x w = 0 := (Cocycle.symmetry M hm x w).trans (DFunLike.congr_fun (mem_ker.mp hw) x)
    have e := DFunLike.congr_fun (mem_ker.mp hx) w
    simpa only [N,LinearMap.add_apply,he,zero_add,LinearMap.zero_apply] using e
  have sub : ker N ≤ ker M := by
    intro x hx
    have aux : ∀ i j k l r s : F, i*l+j*k ≠ 0 → r*j+s*i = 0 →
        r*l+s*k = 0 → r = 0 ∧ s = 0 := by decide
    obtain ⟨u,w⟩ := aux (a v) (b v) (a z) (b z) (a x) (b x) ne (van x hx v hv) (van x hx z hz)
    simpa [N,wedge,mem_ker,u,w] using hx
  have eq : ker N = ker M := by
    have r := N.finrank_range_add_finrank_ker
    have s := M.finrank_range_add_finrank_ker
    change finrank F (range N) = finrank F (range M) at h
    exact Submodule.eq_of_le_of_finrank_eq sub (by omega)
  exact ne (van v (eq.symm ▸ hv) z hz)

/-- In even dimension a jointly spanning pair cannot generate a
nontrivial constant-rank affine space of alternating forms. -/
theorem nonconstant (span : range f ⊔ range g = ⊤) (varies : directions f g ≠ ⊥)
    (even : Even (finrank F V)) (M : Form) (alt : Alt M) :
    ∃ D ∈ directions f g, rk (M+D) ≠ rk M := by
  by_contra! h
  obtain ⟨v,nz,hv⟩ := separating_vector f g span varies
  obtain ⟨D,hD,inK⟩ := hit f g v hv M alt
  have ha : Alt (M+D) := fun x => by simp [alt x,direction_alt f g hD x]
  have e : ker (M+D) = F ∙ v := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (by rintro _ (rfl : _ = v); exact inK))
    intro z hz
    have eq (u : U) : rk (M+D+wedge (f u) (g u)) = rk (M+D) := by
      rw [h _ hD,add_assoc]
      exact h _ ((directions f g).add_mem hD (Submodule.subset_span ⟨u,rfl⟩))
    rcases hv z (fun u => update _ ha (f u) (g u) (eq u) v z inK hz) with rfl|rfl
    · exact Submodule.zero_mem _
    exact Submodule.mem_span_singleton_self _
  have dim := (M+D).finrank_range_add_finrank_ker
  rw [e,finrank_span_singleton nz] at dim
  obtain ⟨l,hl⟩ := even_rank ha
  obtain ⟨k,hk⟩ := even
  unfold rk at hl
  omega

end
end SelmerDescent.NonConstant

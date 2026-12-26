import CondensedZenith.LowerGCD

/-! Integer active sets and the edge test on normalized directions. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedZenith.Anisotropic
open CondensedFrontier.Lower
open Finset
open scoped Classical

structure Cone where
  rows : Finset Row
  rays : Finset Ray

def Cone.view (s : Cone) : Poly :=
  ⟨s.rows.image Row.plane,s.rays.image Ray.norm⟩
def Cone.regular (s : Cone) := ∀ x ∈ s.rays, 0 < x.top 0
def sameRay (x y : Ray) := ∀ i, x.tail i * y.top 0 = y.tail i * x.top 0
def bits (s : Cone) (x : Ray) := s.rows.filter fun p => p.value x = 0
def neighbors (s : Cone) (x y : Ray) :=
  3 ≤ (bits s x ∩ bits s y).card ∧
  ∀ w ∈ s.rays, bits s x ∩ bits s y ⊆ bits s w → sameRay w x ∨ sameRay w y

variable {s : Cone} {x y w : Ray}

lemma sameRaySpec (hx : 0 < x.top 0) (hy : 0 < y.top 0) :
    sameRay x y ↔ x.norm = y.norm := by
  rw [sameRay,funext_iff]
  apply forall_congr'
  intro i
  unfold Ray.norm
  rw [div_eq_div_iff (by exact_mod_cast hx.ne') (by exact_mod_cast hy.ne')]
  norm_cast

lemma bitsSpec (s : Cone) (hx : 0 < x.top 0) :
    (bits s x).image Row.plane = tight s.view.rows x.norm := by
  ext f
  rw [mem_image,tightMember]
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨hh,he⟩ := mem_filter.mp hp
    exact ⟨mem_image_of_mem _ hh,(rowZero p hx).mp he⟩
  rintro ⟨hm,hv⟩
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
  exact ⟨p,mem_filter.mpr ⟨hp,(rowZero p hx).mpr hv⟩,rfl⟩

lemma sharedBits (s : Cone) (hx : 0 < x.top 0) (hy : 0 < y.top 0) :
    (bits s x ∩ bits s y).image Row.plane =
      tight s.view.rows x.norm ∩ tight s.view.rows y.norm := by
  rw [← bitsSpec s hx,← bitsSpec s hy]
  ext f
  rw [mem_image,mem_inter,mem_image,mem_image]
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨⟨p,(mem_inter.mp hp).1,rfl⟩,⟨p,(mem_inter.mp hp).2,rfl⟩⟩
  rintro ⟨⟨p,hp,rfl⟩,⟨q,hq,he⟩⟩
  obtain rfl := rowInj he
  exact ⟨q,mem_inter.mpr ⟨hp,hq⟩,rfl⟩

lemma coveredBits (s : Cone) (hx : 0 < x.top 0) (hy : 0 < y.top 0) (hw : 0 < w.top 0) :
    bits s x ∩ bits s y ⊆ bits s w ↔
      tight s.view.rows x.norm ∩ tight s.view.rows y.norm ⊆ tight s.view.rows w.norm := by
  rw [← sharedBits s hx hy,← bitsSpec s hw]
  constructor
  · exact fun h => image_mono _ h
  intro h p hp
  obtain ⟨q,hq,he⟩ := mem_image.mp (h (mem_image_of_mem _ hp))
  exact rowInj he ▸ hq

theorem neighborsSpec (h : s.regular) (hx : x ∈ s.rays) (hy : y ∈ s.rays) :
    neighbors s x y ↔ edgeTest s.view x.norm y.norm := by
  have ha := h x hx
  have hb := h y hy
  rw [neighbors,edgeTest,← sharedBits s ha hb,card_image_of_injective _ rowInj]
  apply and_congr Iff.rfl
  constructor
  · intro hh z hz hc
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    rw [sharedBits s ha hb] at hc
    rw [← sameRaySpec (h u hu) ha,← sameRaySpec (h u hu) hb]
    exact hh u hu ((coveredBits s ha hb (h u hu)).mpr hc)
  intro hh u hu hc
  rw [sameRaySpec (h u hu) ha,sameRaySpec (h u hu) hb]
  rw [sharedBits s ha hb] at hh
  exact hh _ (mem_image_of_mem _ hu) ((coveredBits s ha hb (h u hu)).mp hc)

end CondensedZenith.Anisotropic

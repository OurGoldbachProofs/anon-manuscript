import CondensedZenith.LowerClip

/-! Exact finite update on a list of normalized rays. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedZenith.Anisotropic
open CondensedFrontier.Lower
open Finset
open scoped Classical

structure Poly where
  rows : Finset Plane
  rays : Finset Vec

def represents (s : Poly) (Q : Finset Plane) :=
  noEscape s.rows ∧ (∀ z, feasible s.rows z ↔ feasible Q z) ∧
    (∀ z, z ∈ s.rays ↔ vertex s.rows z)

def edgeTest (s : Poly) (x y : Vec) :=
  3 ≤ (tight s.rows x ∩ tight s.rows y).card ∧
  ∀ w ∈ s.rays, tight s.rows x ∩ tight s.rows y ⊆ tight s.rows w → w=x ∨ w=y

def pairs (s : Poly) (p : Plane) : Finset (Vec × Vec) :=
  (s.rays ×ˢ s.rays).filter fun a =>
    edgeTest s a.1 a.2 ∧ 0 < slack p a.1 ∧ slack p a.2 < 0

def recompute (s : Poly) (p : Plane) : Finset Vec :=
  (s.rays.filter fun z => 0 ≤ slack p z) ∪
    (pairs s p).image fun a => crossingPoint p a.1 a.2

def update (s : Poly) (p : Plane) : Poly :=
  if ∀ v ∈ s.rays, 0 ≤ slack p v then s else ⟨insert p s.rows,recompute s p⟩

variable {s : Poly} {Q : Finset Plane}

lemma edgeTestSpec (h : represents s Q) (x y : Vec) :
    edgeTest s x y ↔ linked s.rows x y := by
  simp only [edgeTest,linked,h.2.2]

lemma recomputeSpec (h : represents s Q) (p : Plane) (z : Vec) :
    z ∈ recompute s p ↔ vertex (insert p s.rows) z := by
  rw [clipped h.1,recompute,mem_union,mem_filter,h.2.2]
  apply or_congr Iff.rfl
  constructor
  · intro hz
    obtain ⟨⟨x,y⟩,he,hz⟩ := mem_image.mp hz
    obtain ⟨hp,hl,hx,hy⟩ := mem_filter.mp he
    exact ⟨x,y,(h.2.2 x).mp (mem_product.mp hp).1,(h.2.2 y).mp (mem_product.mp hp).2,
      (edgeTestSpec h x y).mp hl,hx,hy,hz.symm⟩
  rintro ⟨x,y,hx,hy,hl,hp,hn,rfl⟩
  exact mem_image.mpr ⟨(x,y),mem_filter.mpr
    ⟨mem_product.mpr ⟨(h.2.2 x).mpr hx,(h.2.2 y).mpr hy⟩,
      (edgeTestSpec h x y).mpr hl,hp,hn⟩,rfl⟩

/-- Omitting a redundant row and its active bits preserves the same invariant
as an ordinary update. -/
theorem updateSpec (h : represents s Q) (p : Plane) :
    represents (update s p) (insert p Q) := by
  have hi (z : Vec) : feasible (insert p s.rows) z ↔ feasible (insert p Q) z := by
    rw [feasibleInsert,feasibleInsert,h.2.1]
  unfold update
  split
  · rename_i hr
    refine ⟨h.1,?_,h.2.2⟩
    intro z
    rw [← hi z,redundantCut h.1 (fun v hv => hr v ((h.2.2 v).mpr hv))]
  exact ⟨noEscapeInsert h.1 p,hi,recomputeSpec h p⟩

end CondensedZenith.Anisotropic

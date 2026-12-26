import CondensedZenith.LowerBits

/-! The all-integer ray update computes the real polyhedral update. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedZenith.Anisotropic
open CondensedFrontier.Lower
open Finset
open scoped Classical

def paths (s : Cone) (p : Row) :=
  (s.rays ×ˢ s.rays).filter fun a =>
    neighbors s a.1 a.2 ∧ 0 < p.value a.1 ∧ p.value a.2 < 0
def rebuild (s : Cone) (p : Row) :=
  (s.rays.filter fun x => 0 ≤ p.value x) ∪
    (paths s p).image fun a => meet p a.1 a.2
def step (s : Cone) (p : Row) : Cone :=
  if ∀ x ∈ s.rays, 0 ≤ p.value x then s else ⟨insert p s.rows,rebuild s p⟩

variable {s : Cone} {p : Row} {x y : Ray}

lemma pathPoint (h : s.regular) (hp : (x,y) ∈ paths s p) :
    (x.norm,y.norm) ∈ pairs s.view p.plane ∧ 0 < (meet p x y).top 0 ∧
      (meet p x y).norm = crossingPoint p.plane x.norm y.norm := by
  obtain ⟨ht,hn,ha,hb⟩ := mem_filter.mp hp
  obtain ⟨hx,hy⟩ := mem_product.mp ht
  refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩,
    (neighborsSpec h hx hy).mp hn,(rowPositive p (h _ hx)).mp ha,
    (rowNegative p (h _ hy)).mp hb⟩,meetSpec (h _ hx) (h _ hy) ha hb⟩

lemma pathLifts (h : s.regular) {a b : Vec} (hp : (a,b) ∈ pairs s.view p.plane) :
    ∃ x y, (x,y) ∈ paths s p ∧ x.norm = a ∧ y.norm = b := by
  obtain ⟨ht,hn,ha,hb⟩ := mem_filter.mp hp
  obtain ⟨hf,hg⟩ := mem_product.mp ht
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hf
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hg
  exact ⟨x,y,mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,(neighborsSpec h hx hy).mpr hn,
    (rowPositive p (h _ hx)).mpr ha,(rowNegative p (h _ hy)).mpr hb⟩,rfl,rfl⟩

lemma rebuildSpec (h : s.regular) (p : Row) :
    (rebuild s p).image Ray.norm = recompute s.view p.plane := by
  ext z
  rw [mem_image,recompute,mem_union,mem_filter,mem_image]
  constructor
  · rintro ⟨u,hu,rfl⟩
    rcases mem_union.mp hu with hq|hq
    · obtain ⟨hx,he⟩ := mem_filter.mp hq
      exact Or.inl ⟨mem_image_of_mem _ hx,(rowNonnegative p (h _ hx)).mp he⟩
    obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨he,_,he'⟩ := pathPoint h hp
    exact Or.inr ⟨(x.norm,y.norm),he,he'.symm⟩
  rintro (⟨hz,hz'⟩|⟨⟨a,b⟩,hp,rfl⟩)
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact ⟨x,mem_union.mpr (Or.inl (mem_filter.mpr
      ⟨hx,(rowNonnegative p (h _ hx)).mpr hz'⟩)),rfl⟩
  obtain ⟨x,y,hh,rfl,rfl⟩ := pathLifts h hp
  exact ⟨meet p x y,mem_union.mpr (Or.inr
    (mem_image.mpr ⟨(x,y),hh,rfl⟩)),(pathPoint h hh).2.2⟩

lemma noCutSpec (h : s.regular) (p : Row) :
    (∀ x ∈ s.rays, 0 ≤ p.value x) ↔
    ∀ z ∈ s.view.rays, 0 ≤ slack p.plane z := by
  constructor
  · intro ha z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact (rowNonnegative p (h _ hx)).mp (ha x hx)
  exact fun ha x hx => (rowNonnegative p (h _ hx)).mpr (ha _ (mem_image_of_mem _ hx))

theorem stepSpec (h : s.regular) (p : Row) :
    (step s p).regular ∧ (step s p).view = update s.view p.plane := by
  unfold step update
  simp only [← noCutSpec h p]
  split
  · exact ⟨h,rfl⟩
  constructor
  · intro z hz
    rcases mem_union.mp hz with hz|hz
    · exact h z (mem_filter.mp hz).1
    obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp hz
    exact (pathPoint h hp).2.1
  simp only [Cone.view,image_insert,rebuildSpec h]

end CondensedZenith.Anisotropic

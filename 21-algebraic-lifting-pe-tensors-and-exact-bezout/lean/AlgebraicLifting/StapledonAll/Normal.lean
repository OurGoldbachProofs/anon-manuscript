import AlgebraicLifting.StapledonAll.Prism

/-! From the strip estimates to affine equivalence of the full convex sets. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.StapledonAll

open HStarV7 Intersection Intersection.Edge Intersection.Pick MeasureTheory
open scoped Pointwise


theorem image_hull4 (A : GridMap) (a b c d : ℝ × ℝ) :
    A.real '' (convexHull ℝ {a,b,c,d}) =
      convexHull ℝ {A.real a,A.real b,A.real c,A.real d} := by
  change A.real.toAffineMap '' _ = _
  rw [AffineMap.image_convexHull]
  simp

theorem lawrence_swap (p q : ℕ) : Unimodular (lawrence p q) (lawrence q p) := by
  let A := ((GridMap.shear 0).trans GridMap.reverseX).trans
    ((GridMap.translate (1,0)).trans (GridMap.shear 0))
  have eq (x y : ℝ) : A.real (x,y) = (x,1-y) := by
    change (x+(↑(0:ℤ) : ℝ) - (↑(0:ℤ) : ℝ)*(-(y-(↑(0:ℤ):ℝ)*x)+(↑(1:ℤ):ℝ)),
      -(y-(↑(0:ℤ):ℝ)*x)+(↑(1:ℤ):ℝ)) = _
    simp [sub_eq_add_neg,add_comm]
  refine ⟨A,?_⟩
  rw [lawrence,lawrence,image_hull4]
  simp only [eq,sub_zero,sub_self]
  congr 1
  ext z
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  tauto

theorem thin {P : Polygon} (hp : P.xmin+1 = P.xmax) :
    ∃ p q : ℕ, p ≤ q ∧ Unimodular P.body (lawrence p q) := by
  obtain ⟨b,l,hl,hb⟩ := end_column P P.xmin (Or.inl rfl)
  obtain ⟨c,r,hr,hc⟩ := end_column P P.xmax (Or.inr rfl)
  let A := straighten P.xmin b (c-b)
  let S := A.real '' P.body
  let p := l.toNat
  let q := r.toNat
  have hp' : (p:ℝ) = l := by rw [←Int.cast_natCast,Int.toNat_of_nonneg hl]
  have hq' : (q:ℝ) = r := by rw [←Int.cast_natCast,Int.toNat_of_nonneg hr]
  have eq (x y : ℝ) :
      (x,y) ∈ S ↔ (x+P.xmin,y+b+((c:ℝ)-b)*x) ∈ P.body := by
    have h : A.real (x+P.xmin,y+b+((c:ℝ)-b)*x) = (x,y) := by
      rw [show A = _ from rfl,straighten_apply,Int.cast_sub]
      ext <;> simp
      ring
    constructor
    · rintro ⟨w,hw,he⟩
      exact A.real.injective (he.trans h.symm) ▸ hw
    exact fun h' => ⟨_,h',h⟩
  have el (y : ℝ) : (0,y) ∈ S ↔ 0 ≤ y ∧ y ≤ p := by
    rw [eq,zero_add,mul_zero,add_zero,hb,hp']
    constructor <;> intro h <;> constructor <;> linarith
  have he : 1+(P.xmin:ℝ) = P.xmax := by rw [add_comm]; exact_mod_cast hp
  have er (y : ℝ) : (1,y) ∈ S ↔ 0 ≤ y ∧ y ≤ q := by
    rw [eq,he,mul_one,hc,hq']
    constructor <;> intro h <;> constructor <;> linarith
  let T := convexHull ℝ ({(0,0),(1,0),(0,(p:ℝ)),(1,(q:ℝ))} : Set (ℝ × ℝ))
  have hT (z : ℝ × ℝ) (hz : z ∈ ({(0,0),(1,0),(0,(p:ℝ)),(1,(q:ℝ))} : Set _)) :
      z ∈ T := subset_convexHull _ _ hz
  have e : S = T := by
    apply Set.Subset.antisymm
    · apply hull_grid A _ (convex_convexHull _ _)
      intro i j h
      have hz := P.proj.le (show (i:ℝ)+P.xmin ∈ Prod.fst '' P.body from ⟨_,(eq _ _).mp h,rfl⟩)
      have hv : P.xmin ≤ i+P.xmin ∧ i+P.xmin ≤ P.xmax :=
        by exact_mod_cast And.intro hz.1 hz.2
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · rw [Int.cast_zero] at h ⊢
        exact vertical (p := p) (convex_convexHull _ _) (hT _ (by simp)) (hT _ (by simp))
          ((el _).mp h).1 ((el _).mp h).2
      rw [Int.cast_one] at h ⊢
      exact vertical (p := q) (convex_convexHull _ _) (hT _ (by simp)) (hT _ (by simp))
        ((er _).mp h).1 ((er _).mp h).2
    apply convexHull_min _ (image_convex A P)
    change _ ⊆ S
    simp [Set.insert_subset_iff,el,er]
  have u : Unimodular P.body (lawrence p q) := by
    apply Unimodular.trans (show Unimodular P.body T from ⟨A,e⟩)
    refine ⟨GridMap.shear 0,?_⟩
    have apply' (x y : ℝ) : (GridMap.shear 0).real (x,y) = (y,x) := by
      change (y-(↑(0:ℤ):ℝ)*x,x) = _
      simp
    unfold T lawrence
    rw [image_hull4]
    simp only [apply']
  rcases le_total p q with h|h
  · exact ⟨p,q,h,u⟩
  exact ⟨q,p,h,u.trans (lawrence_swap p q)⟩

theorem twoDelta_subset {S : Set (ℝ × ℝ)} (h : Convex ℝ S)
    (h₁ : (0,0) ∈ S) (h₂ : (2,0) ∈ S) (h₃ : (0,2) ∈ S) :
    twoDelta.body ⊆ S := by
  apply convexHull_min _ h
  rintro _ ⟨v,hv,rfl⟩
  simp only [twoDelta,rightTriangle,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl <;> norm_num [embed] <;> assumption

theorem wide {P : Polygon} (hf : (interior P.body).Nonempty) (hi : inside P.body = 0)
    (hn : Narrow P) (hp : P.xmin+2 ≤ P.xmax) : Unimodular P.body twoDelta.body := by
  obtain ⟨S,l,hS,D⟩ := straight_strip hf hi hn hp
  have hp' : 2 ≤ spanX P := by rw [spanX,←Int.cast_sub]; exact_mod_cast
    (show 2 ≤ P.xmax-P.xmin by omega)
  obtain ⟨he,h⟩ := D.alternatives hp'
  apply hS.trans
  rcases h with ⟨rfl,h⟩|⟨rfl,h,h'⟩
  · have e : S = twoDelta.body := by
      apply Set.Subset.antisymm _ (twoDelta_subset D.convex D.left h D.top)
      apply D.hull twoDelta.body (convex_hull _)
      intro i j ht
      rw [twoDelta_mem]
      rcases D.grid_cases ht with e|e <;> constructor <;> first | linarith | constructor <;> linarith
    exact ⟨GridMap.refl,(Set.image_id _).trans e⟩
  let B := GridMap.reverseX.trans (GridMap.translate (2,0))
  have hb (x y : ℝ) : B.real (x,y) = (2-x,y) := by
    change (-x+(↑(2:ℤ):ℝ),y+(↑(0:ℤ):ℝ)) = _
    push_cast
    ext <;> simp
    ring
  refine ⟨B,Set.Subset.antisymm ?_ ?_⟩
  · have e : S ⊆ B.real ⁻¹' twoDelta.body := by
      apply D.hull (B.real ⁻¹' twoDelta.body) ((show Convex ℝ twoDelta.body from convex_hull _).affine_preimage
        B.real.toAffineMap)
      intro i j ht
      rw [Set.mem_preimage,hb,twoDelta_mem]
      have hu := (D.rangeX _ _ ht).2
      rcases D.grid_cases ht with e|e <;> constructor <;> first | linarith | constructor <;> linarith
    exact Set.image_subset_iff.mpr e
  apply twoDelta_subset (S := B.real '' S) (D.convex.affine_image B.real.toAffineMap)
  · exact ⟨_,h,by rw [hb,sub_self]⟩
  · exact ⟨_,D.left,by rw [hb,sub_zero]⟩
  exact ⟨_,h',by rw [hb,sub_self]⟩

end AlgebraicLifting.StapledonAll

import AlgebraicLifting.Intersection.LineDrop

/-! # A planar example with exact Newton polytopes

The equations are X − 1 and (X − 1)(Y² + a) + Y − 1. The four
corners of the second rectangle occur when a and a + 1 are nonzero.
-/

noncomputable section
namespace AlgebraicLifting.Intersection.Drop
open MvPolynomial MixedVolume Finset
variable {K : Type} [Field K]

def exponent (i j : ℕ) : Exponent := Finsupp.single 0 i + Finsupp.single 1 j

theorem exponent_zero (i j : ℕ) : exponent i j 0 = i := by simp [exponent]
theorem exponent_one (i j : ℕ) : exponent i j 1 = j := by simp [exponent]

theorem exponent_eq {i j k l : ℕ} :
    exponent i j = exponent k l ↔ i = k ∧ j = l := by
  constructor
  · intro h
    have h₁ := congrFun (congrArg DFunLike.coe h) 0
    have h₂ := congrFun (congrArg DFunLike.coe h) 1
    simpa [exponent_zero,exponent_one] using And.intro h₁ h₂
  · rintro ⟨rfl,rfl⟩; rfl

def exampleRow (a : K) : Bivar K :=
  (X 0 - 1) * (X 1 ^ 2 + C a) + (X 1 - 1)

theorem row_expansion (a : K) :
    exampleRow a =
      monomial (exponent 1 2) 1 - monomial (exponent 0 2) 1 +
      monomial (exponent 1 0) a + monomial (exponent 0 1) 1 -
      monomial (exponent 0 0) (a+1) := by
  simp only [expand,exponent_zero,exponent_one,map_add,map_one,pow_zero,pow_one,exampleRow]
  ring

theorem example_support {a : K} (ha : a ≠ 0) (ha' : a + 1 ≠ 0) :
    (exampleRow a).support =
      {exponent 1 2,exponent 0 2,exponent 1 0,exponent 0 1,exponent 0 0} := by
  classical
  ext e
  rw [mem_support_iff,row_expansion]
  simp only [coeff_sub,AddMonoidAlgebra.coeff_add,coeff_monomial,mem_insert,mem_singleton]
  by_cases h₁ : exponent 1 2 = e
  · subst e; norm_num [exponent_eq]
  by_cases h₂ : exponent 0 2 = e
  · subst e; norm_num [exponent_eq]
  by_cases h₃ : exponent 1 0 = e
  · subst e; norm_num [exponent_eq,ha]
  by_cases h₄ : exponent 0 1 = e
  · subst e; norm_num [exponent_eq]
  by_cases h₅ : exponent 0 0 = e
  · subst e; norm_num [exponent_eq]
    intro h
    apply ha'
    linear_combination -h
  simp [h₁,h₂,h₃,h₄,h₅,Ne.symm h₁,Ne.symm h₂,Ne.symm h₃,Ne.symm h₄,Ne.symm h₅]

theorem first_support (K : Type) [Field K] :
    (X 0 - C (1 : K) : Bivar K).support = {exponent 1 0,exponent 0 0} := by
  have h : (X 0 - C (1 : K) : Bivar K) =
      monomial (exponent 1 0) 1 - monomial (exponent 0 0) 1 := by
    simp [expand,exponent_zero,exponent_one]
  ext e
  rw [mem_support_iff,h]
  simp only [coeff_sub,coeff_monomial,mem_insert,mem_singleton]
  by_cases h₁ : exponent 1 0 = e
  · subst e; norm_num [exponent_eq]
  by_cases h₂ : exponent 0 0 = e
  · subst e; norm_num [exponent_eq]
  simp [h₁,h₂,Ne.symm h₁,Ne.symm h₂]


def linePoly : MixedVolume.Poly (Fin 2) := ⟨{![1,0],![0,0]}, by simp⟩

def rectangle : MixedVolume.Poly (Fin 2) :=
  ⟨{![1,2],![0,2],![1,0],![0,1],![0,0]},by simp⟩

def polygons : Fin 2 → MixedVolume.Poly (Fin 2) := ![linePoly,rectangle]

theorem exponent_vector (i j : ℕ) : Finsupp.equivFunOnFinite (exponent i j) = ![i,j] := by
  funext k
  fin_cases k
  · exact exponent_zero i j
  · exact exponent_one i j

theorem exact_support {a : K} (ha : a ≠ 0) (ha' : a+1 ≠ 0) (i : Fin 2) :
    (polygons i).verts = ((pair 1 (exampleRow a) i).support.image Finsupp.equivFunOnFinite) := by
  fin_cases i
  · change linePoly.verts = ((X 0 - C (1 : K) : Bivar K).support.image _)
    rw [first_support]
    simp [linePoly,exponent_vector]
  · change rectangle.verts = ((exampleRow a).support.image _)
    rw [example_support ha ha']
    simp [rectangle,exponent_vector]

theorem example_mem {a : K} (ha : a ≠ 0) (ha' : a+1 ≠ 0) (i : Fin 2) :
    pair 1 (exampleRow a) i ∈ slice K (polygons i).body := by
  rw [MixedVolume.Poly.body,exact_support ha ha']
  exact mem_slice.mpr fun e he => hull_mem (mem_image_of_mem _ he)

theorem span_horizontal {P : MixedVolume.Poly (Fin 2)} {t : ℕ}
    (hl : ![0,t] ∈ P.verts) (hr : ![1,t] ∈ P.verts) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ![x,(t : ℝ)] ∈ P.body := by
  have he : (1-x) • embed ![0,t] + x • embed ![1,t] = ![x,(t : ℝ)] := by
    funext i
    fin_cases i <;> simp [embed]
    ring
  rw [← he]
  exact P.conv (hull_mem hl) (hull_mem hr) (sub_nonneg.mpr hx') hx (by ring)

theorem line_body : (polygons 0).body = box 1 0 := by
  change linePoly.body = _
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ (convex_Icc _ _)
    rintro _ ⟨u,hu,rfl⟩
    simp only [linePoly,Finset.mem_coe,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl <;> simp [mem_box,embed]
  intro u hu
  obtain ⟨h₀,h₁,h₂⟩ := mem_line.mp hu
  have he : u = ![u 0,((0 : ℕ) : ℝ)] := by
    funext i
    fin_cases i <;> simp [h₂]
  rw [he]
  exact span_horizontal (P := linePoly) (by simp [linePoly]) (by simp [linePoly]) h₀ h₁

theorem rectangle_body : (polygons 1).body = box 1 2 := by
  change rectangle.body = _
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ (convex_Icc _ _)
    rintro _ ⟨u,hu,rfl⟩
    simp only [rectangle,Finset.mem_coe,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl <;> norm_num [mem_box,embed]
  intro u hu
  obtain ⟨h₀,h₁,h₂,h₃⟩ := mem_box.mp hu
  norm_num at h₁ h₃
  have h (t : ℕ) (ht : t = 0 ∨ t = 2) : ![u 0,(t : ℝ)] ∈ rectangle.body := by
    apply span_horizontal _ _ h₀ h₁ <;> rcases ht with rfl|rfl <;> simp [rectangle]
  have he : (1-u 1/2) • ![u 0,((0 : ℕ) : ℝ)] + (u 1/2) • ![u 0,((2 : ℕ) : ℝ)] = u := by
    funext i
    fin_cases i <;> simp
    ring
  rw [← he]
  exact rectangle.conv (h _ (Or.inl rfl)) (h _ (Or.inr rfl)) (by linarith) (by linarith)
    (by ring)

end AlgebraicLifting.Intersection.Drop

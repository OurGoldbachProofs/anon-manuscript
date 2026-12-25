import AlgebraicLifting.Intersection.LineDropSupport

/-! # Finiteness without the facial condition

The actual Newton segment and rectangle have mixed volume two.
The affine system has one isolated torus zero of length one.
The two nonzero initial equations on the upper faces vanish there.
-/

noncomputable section
namespace AlgebraicLifting.Intersection.Drop
open MvPolynomial MixedVolume Finset
variable {K : Type} [Field K]

def upward : Fin 2 → ℤ := ![0,-1]

theorem upward_ne : upward ≠ 0 := by
  intro e
  have h := congrFun e 1
  norm_num [upward] at h

theorem upper_form {a : K} (ha : a ≠ 0) (ha' : a+1 ≠ 0) :
    initialForm (polygons 1) upward (exampleRow a) =
      (X 0 - 1) * X 1 ^ 2 := by
  have hs : exampleRow a ∈ slice K (polygons 1).body := example_mem ha ha' 1
  rw [box_initial rectangle_body hs (w := upward) (by decide)
    (Or.inr ⟨by decide,rfl⟩),horizontal,example_support ha ha']
  have hc₁ : (exampleRow a).coeff (exponent 1 2) = 1 := by
    rw [row_expansion]
    norm_num [coeff_monomial,exponent_eq]
  have hc₂ : (exampleRow a).coeff (exponent 0 2) = -1 := by
    rw [row_expansion]
    norm_num [coeff_monomial,exponent_eq]
  have he : ({exponent 1 2,exponent 0 2,exponent 1 0,exponent 0 1,exponent 0 0} :
      Finset Exponent).filter (fun e => e 1 = 2) = {exponent 1 2,exponent 0 2} := by
    simp [Finset.filter_insert, Finset.filter_singleton, exponent_one]
  rw [he,Finset.sum_insert (by simp [exponent_eq]),Finset.sum_singleton,hc₁,hc₂]
  simp [exponent_one,expand,exponent_zero]
  ring

theorem example_face {a : K} (ha : a ≠ 0) (ha' : a+1 ≠ 0) :
    TorusZero (fun i => initialForm (polygons i) upward (pair 1 (exampleRow a) i)) 1 := by
  refine ⟨fun _ => one_ne_zero,?_⟩
  intro i
  fin_cases i
  · change eval (1 : Fin 2 → K) (initialForm (polygons 0) upward (X 0 - C 1)) = 0
    rw [initial_line 1 line_body _ (by decide)]
    simp
  · change eval (1 : Fin 2 → K) (initialForm (polygons 1) upward (exampleRow a)) = 0
    rw [upper_form ha ha']
    simp

theorem example_bad {a : K} (ha : a ≠ 0) (ha' : a+1 ≠ 0) :
    ¬ BernsteinCondition polygons (pair 1 (exampleRow a)) :=
  fun h => h upward upward_ne 1 (example_face ha ha')

theorem example_zeros (a : K) (x : Fin 2 → K) :
    TorusZero (pair 1 (exampleRow a)) x ↔ x = 1 := by
  constructor
  · intro h
    have hx : x 0 = 1 := by simpa [pair,sub_eq_zero] using h.2 0
    have hy : x 1 = 1 := by simpa [pair,exampleRow,hx,sub_eq_zero] using h.2 1
    funext i
    fin_cases i
    · exact hx
    · exact hy
  rintro rfl
  exact ⟨fun _ => one_ne_zero, fun i => by fin_cases i <;> simp [pair,exampleRow]⟩

theorem example_isolated (a : K) : IsIsolatedZero (pair 1 (exampleRow a)) 1 := by
  refine ⟨((example_zeros a 1).mpr rfl).2,?_⟩
  intro I _ hf hle
  refine le_antisymm hle ?_
  let φ := Ideal.Quotient.mk I
  have hx : φ (X 0) = 1 := by
    have h : φ (X 0 - C 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hf 0)
    simpa [sub_eq_zero] using h
  have hy : φ (X 1) = 1 := by
    have h : φ (exampleRow a) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hf 1)
    simpa [exampleRow,hx,sub_eq_zero] using h
  have hg : φ = (φ.comp C).comp (eval (1 : Fin 2 → K)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i
      fin_cases i <;> simp [hx,hy]
  intro p hp
  change eval (1 : Fin 2 → K) p = 0 at hp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change φ p = 0
  rw [hg,RingHom.comp_apply,hp,map_zero]

theorem example_length {a : K} (ha : a ≠ 0) (ha' : a+1 ≠ 0) :
    MixedVolume.multiplicity (pair 1 (exampleRow a)) 1 = 1 := by
  classical
  have hi := example_isolated a
  have hm := strict_degree one_ne_zero line_body rectangle_body
    (p := exampleRow a) (example_mem ha ha' 1) (example_bad ha ha') {1}
    (by simp) (by simpa using hi)
  rw [Finset.sum_singleton] at hm
  have := hi.finite
  have : Nontrivial (localIntersection (pair 1 (exampleRow a)) 1) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top
      (IsLocalRing.maximalIdeal.isMaximal _).ne_top hi.le_maximal)
  exact le_antisymm hm (show 0 < MixedVolume.multiplicity (pair 1 (exampleRow a)) 1 from Module.finrank_pos)

/-- A strict deficit with no enlarged supports, over any infinite field. -/
theorem finite_strict_drop (K : Type) [Field K] [Infinite K] :
    ∃ f : Fin 2 → Bivar K,
      (∀ i, (polygons i).verts = (f i).support.image Finsupp.equivFunOnFinite) ∧
      (∀ i, f i ∈ slice K (polygons i).body) ∧
      TorusZero (fun i => initialForm (polygons i) upward (f i)) 1 ∧
      ¬ BernsteinCondition polygons f ∧
      (∀ x, TorusZero f x ↔ x = 1) ∧ IsIsolatedZero f 1 ∧
      MixedVolume.multiplicity f 1 = 1 ∧ mixedVolume (fun i => (polygons i).body) = 2 := by
  classical
  obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset ({0,-1} : Finset K)
  simp only [mem_insert,mem_singleton,not_or] at ha
  have h : a+1 ≠ 0 := fun he => ha.2 (eq_neg_of_add_eq_zero_left he)
  refine ⟨pair 1 (exampleRow a),exact_support ha.1 h,example_mem ha.1 h,
    example_face ha.1 h, example_bad ha.1 h,example_zeros a,example_isolated a,
    example_length ha.1 h,?_⟩
  rw [line_rectangle_volume line_body rectangle_body]
  norm_num

end AlgebraicLifting.Intersection.Drop

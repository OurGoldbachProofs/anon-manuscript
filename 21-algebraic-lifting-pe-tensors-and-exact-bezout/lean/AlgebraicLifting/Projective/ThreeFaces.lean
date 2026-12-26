import AlgebraicLifting.Convex.NewtonFactors

/-! A system with positive mixed volume and bad exposed edges of its
actual Newton polytopes. -/
set_option Elab.async false
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace AlgebraicLifting.Projective.Three
open MeasureTheory MixedVolume MvPolynomial Intersection AlgebraicLifting.Convex
open scoped Pointwise
variable {K : Type} [Field K]

abbrev I := Fin 3
def direction (i : I) (b : Bool) : I → ℕ := Pi.single (if b then i else 0) 1
def constants (a : K) (b : Bool) : K := if b then a else 1
def regions (i : I) := factorPoly (direction i) Finset.univ
def rows (a : K) (i : I) := factorRow (direction i) (constants a) Finset.univ

theorem actual {a : K} (ha : a ≠ 0) (i : I) :
    supportHull (rows a i) = (regions i).body := by
  apply factor_hull
  · intro j
    simp [direction]
  intro j; cases j <;> simp [constants,ha]

theorem axis_atom (i : I) : atom K (Pi.single i 1) = X i := by
  have he : Finsupp.equivFunOnFinite.symm (Pi.single i 1 : I → ℕ) = Finsupp.single i 1 := by
    ext j
    simp [Finsupp.single_apply]
  rw [atom,Core.term,he]
  rfl

theorem row_eq (a : K) (i : I) : rows a i = (X i - C a) * (X 0 - 1) := by
  simp only [rows,factorRow,Fintype.prod_bool,direction,constants,binomial,constant_atom,
    Bool.false_eq_true,↓reduceIte,axis_atom,map_one,smul_eq_C_mul,mul_one]

theorem face_eq {a : K} (ha : a ≠ 0) (i : I) (w : I → ℤ) (x : I → K) (hx : ∀ j, x j ≠ 0) :
    eval x (initialForm (regions i) w (rows a i)) = 0 ↔
      w 0 = 0 ∧ x 0 = 1 ∨ w i = 0 ∧ x i = a := by
  have hc (b) : constants a b ≠ 0 := by cases b <;> simp [constants,ha]
  rw [rows,regions,initial_factor_iff _ hc w x hx]
  have he (j : I) : orderAt w (Pi.single j 1) = w j := by
    simp [orderAt,Pi.single_apply,apply_ite]
  simp [Bool.exists_bool,direction,constants,axis_atom,he]

theorem bad_weights {a : K} (ha : a ≠ 0) (w : I → ℤ) :
    (∃ x : I → K, TorusZero (fun i => initialForm (regions i) w (rows a i)) x) ↔
      w 0 = 0 := by
  constructor
  · rintro ⟨x,hx,h⟩
    exact ((face_eq ha 0 w x hx).mp (h 0)).elim And.left And.left
  intro h
  refine ⟨1,fun _ => one_ne_zero,fun i => ?_⟩
  exact (face_eq ha i w 1 (fun _ => one_ne_zero)).mpr (Or.inl ⟨h,rfl⟩)

def weight : I → ℤ := ![0,1,1]

theorem bad {a : K} (ha : a ≠ 0) : ¬ BernsteinCondition regions (rows a) := by
  obtain ⟨x,hx⟩ := (bad_weights ha weight).mpr rfl
  exact fun h => h weight (by decide) x hx

def axis (i : I) : Set (I → ℝ) := segment ℝ 0 (Pi.single i 1)

theorem regions_eq (i : I) : (regions i).body = axis i + axis 0 := by
  have he (j : I) : embed (Pi.single j 1) = Pi.single j 1 := by
    ext k; simp [embed,Pi.single_apply]
  simp [regions,factorPoly_body,factorBody,direction,axis,he]

theorem mixed : mixedVolume (fun i => (regions i).body) = 2 := by
  let A : I → Bool → I → ℝ := fun i b => embed (direction i b)
  have he : (fun i => (regions i).body) = fun i => zonotope (A i) := by
    funext i; exact factorPoly_body _ _
  let e : (Bool × Bool × Bool) ≃ (I → Bool) :=
    ⟨fun p => ![p.1,p.2.1,p.2.2],fun f => (f 0,f 1,f 2),fun _ => rfl,by
      intro f; funext i; fin_cases i <;> rfl⟩
  have ee (p) : e p = ![p.1,p.2.1,p.2.2] := rfl
  rw [he,mixed_zonotopes,← Equiv.sum_comp e]
  norm_num [Fintype.sum_prod_type,Fintype.sum_bool,Matrix.det_fin_three,A,direction,embed,
    Pi.single_apply,ee]

theorem axis_zero (i : I) : 0 ∈ axis i := left_mem_segment ..

theorem axis_level (i : I) {x : I → ℝ} (hx : x ∈ axis i) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, x = t • (Pi.single i (1 : ℝ)) ∧
      heightAt weight x = t * (weight i : ℝ) := by
  rw [axis,segment_eq_image] at hx
  obtain ⟨t,ht,rfl⟩ := hx
  simp only [smul_zero,zero_add]
  refine ⟨t,ht,rfl,?_⟩
  rw [(heightAt_linear weight).map_smul]
  simp [heightAt,Pi.single_apply]

theorem axis_flat {x : I → ℝ} (hx : x ∈ axis 0) : heightAt weight x = 0 := by
  obtain ⟨t,_,_,he⟩ := axis_level _ hx
  rw [he]; simp [weight]

theorem regions_bottom (i : I) : IsBottom weight (regions i).body 0 := by
  have hz : embed (0 : I → ℕ) = 0 := by ext; simp [embed]
  rw [regions_eq]
  refine ⟨⟨0,?_,?_⟩,?_⟩
  · simpa only [hz,zero_add] using Set.add_mem_add (axis_zero i) (axis_zero 0)
  · rw [hz,(heightAt_linear weight).map_zero]
  rintro _ ⟨x,hx,y,hy,rfl⟩
  obtain ⟨t,ht,_,he⟩ := axis_level i hx
  rw [(heightAt_linear weight).map_add,axis_flat hy,add_zero,he]
  exact mul_nonneg ht.1 (by fin_cases i <;> norm_num [weight])

theorem first_edge : lowerFace (regions 0) weight =
    segment ℝ 0 ((2 : ℝ) • (Pi.single (0 : I) (1 : ℝ))) := by
  have he : lowerFace (regions 0) weight = axis 0 + axis 0 := by
    refine Set.Subset.antisymm (fun x hx => (regions_eq 0) ▸ hx.1) ?_
    intro x hx
    refine ⟨(regions_eq 0).symm ▸ hx,fun y hy => ?_⟩
    obtain ⟨u,hu,v,hv,rfl⟩ := Set.mem_add.mp hx
    rw [(heightAt_linear weight).map_add,axis_flat hu,axis_flat hv,zero_add]
    exact (regions_bottom 0).2 y hy
  rw [he]
  have hs : axis 0 + axis 0 = (2:ℝ) • axis 0 := by
    rw [show (2:ℝ) = 1+1 by norm_num,(show Convex ℝ (axis 0) from convex_segment _ _).add_smul
      zero_le_one zero_le_one, one_smul]
  rw [hs,axis,segment_eq_image,segment_eq_image]
  rw [← Set.image_smul,Set.image_image]
  simp only [smul_zero,zero_add,smul_comm (2:ℝ)]

theorem other_edge (i : I) (hi : i ≠ 0) :
    lowerFace (regions i) weight = segment ℝ 0 (Pi.single (0 : I) (1 : ℝ)) := by
  have hz : (0 : I → ℝ) ∈ (regions i).body := by
    rw [regions_eq]
    simpa only [zero_add] using Set.add_mem_add (axis_zero i) (axis_zero 0)
  ext x
  constructor
  · intro h
    have he := h.2 0 hz
    have hx := h.1
    rw [regions_eq] at hx
    obtain ⟨u,hu,v,hv,rfl⟩ := Set.mem_add.mp hx
    obtain ⟨t,ht,ht',he'⟩ := axis_level i hu
    have hw : weight i = 1 := by fin_cases i <;> first | rfl | contradiction
    rw [(heightAt_linear weight).map_add,axis_flat hv,add_zero,he',hw,
      Int.cast_one,mul_one,(heightAt_linear weight).map_zero] at he
    rw [ht',le_antisymm he ht.1,zero_smul,zero_add]
    exact hv
  intro h
  refine ⟨?_,fun y hy => (axis_flat h).trans_le ((regions_bottom i).2 y hy)⟩
  rw [regions_eq]
  simpa only [zero_add] using Set.add_mem_add (axis_zero i) (show x ∈ axis 0 from h)

end AlgebraicLifting.Projective.Three

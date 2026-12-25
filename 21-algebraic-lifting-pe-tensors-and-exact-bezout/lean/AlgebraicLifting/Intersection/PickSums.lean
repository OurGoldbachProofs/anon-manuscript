import AlgebraicLifting.Intersection.PickArea

/-! # Exact quadrature for lattice edges

The sum of a floor and a ceiling changes sign under reflection.
Pairing abscissae on each edge therefore removes all rounding errors.
-/

noncomputable section
namespace AlgebraicLifting.Intersection.Pick
open MeasureTheory Set

variable {V : Finset (ℤ × ℤ)} {P : Set (ℝ × ℝ)} {a b x y : ℝ}

def rounded (x : ℝ) : ℝ := (⌊x⌋ : ℝ) + (⌈x⌉ : ℝ)

theorem rounded_int (z : ℤ) : rounded z = 2 * z := by simp [rounded, two_mul]

theorem rounded_pair {z : ℤ} (h : x + y = z) : rounded x + rounded y = 2 * z := by
  rw [show y = z + -x by linarith, rounded, rounded, Int.floor_intCast_add,
    Int.ceil_intCast_add, Int.floor_neg, Int.ceil_neg]
  push_cast
  ring

theorem integral_pair {f : ℝ → ℝ} (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    {C : ℝ} (h : ∀ t ∈ Icc a b, f t + f (a+b-t) = C) :
    2 * (∫ t in a..b, f t) = (b-a)*C := by
  have hi : IntervalIntegrable (fun t => f (a+b-t)) volume a b := by
    simpa using (hf.comp_sub_left (a+b)).symm
  have e : (∫ t in a..b, f t + f (a+b-t)) = ∫ _t in a..b, C :=
    intervalIntegral.integral_congr (by rw [uIcc_of_le hab]; exact h)
  rw [intervalIntegral.integral_add hf hi, intervalIntegral.integral_comp_sub_left,
    add_sub_cancel_right, add_sub_cancel_left, intervalIntegral.integral_const, smul_eq_mul] at e
  rwa [two_mul]

theorem sum_pair {l r : ℤ} (hlr : l < r) (g : ℤ → ℝ) {C : ℝ}
    (h : ∀ k ∈ Finset.Ioo l r, g k + g (l+r-k) = 2*C) :
    ∑ k ∈ Finset.Ioo l r, g k = (r-l-1 : ℝ)*C := by
  have hp : ∀ k ∈ Finset.Ioo l r, l+r-k ∈ Finset.Ioo l r := by
    simp only [Finset.mem_Ioo]
    omega
  have he : ∑ k ∈ Finset.Ioo l r, g k = ∑ k ∈ Finset.Ioo l r, g (l+r-k) := by
    refine Finset.sum_bij' (fun k _ => l+r-k) (fun k _ => l+r-k) hp hp ?_ ?_ ?_ <;> simp
  have e : (∑ k ∈ Finset.Ioo l r, g k) + (∑ k ∈ Finset.Ioo l r, g (l+r-k)) =
      ∑ _ ∈ Finset.Ioo l r, 2*C := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl h
  rw [← he, Finset.sum_const, nsmul_eq_mul, Int.card_Ioo,
    ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)] at e
  push_cast at e
  linarith

theorem affine_pair {m c : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, f x = m*x+c) (t : ℝ) (ht : t ∈ Icc a b) :
    f t + f (a+b-t) = f a + f b := by
  rw [hf t ht, hf _ (by exact ⟨by linarith [ht.2], by linarith [ht.1]⟩),
    hf a (left_mem_Icc.mpr hab), hf b (right_mem_Icc.mpr hab)]
  ring

theorem edge_sum {l r : ℤ} (hlr : l < r) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume l r) {m c : ℝ}
    (he : ∀ x ∈ Icc (l : ℝ) r, f x = m*x+c)
    (hl : ∃ z : ℤ, f l = z) (hr : ∃ z : ℤ, f r = z) :
    ∑ k ∈ Finset.Ioc l r, rounded (f k) = 2 * (∫ x in (l : ℝ)..r, f x) + f r - f l := by
  have hlr' : (l : ℝ) ≤ r := by exact_mod_cast hlr.le
  obtain ⟨z,hz⟩ := hl
  obtain ⟨w,hw⟩ := hr
  have hsum : ∑ k ∈ Finset.Ioo l r, rounded (f k) = (r-l-1 : ℝ)*(f l + f r) := by
    apply sum_pair hlr (fun i => rounded (f i))
    intro k hk
    obtain ⟨hk₁,hk₂⟩ := Finset.mem_Ioo.mp hk
    have e := affine_pair hlr' he k ⟨by exact_mod_cast hk₁.le,by exact_mod_cast hk₂.le⟩
    rw [← Int.cast_add, ← Int.cast_sub, hz, hw, ← Int.cast_add] at e
    rw [hz, hw, ← Int.cast_add]
    exact rounded_pair e
  rw [← Finset.insert_right_Ioo hlr, Finset.sum_insert (by simp), hsum,
    integral_pair hlr' hf (affine_pair hlr' he), hw, rounded_int]
  ring

def integralHeight (P : Set (ℝ × ℝ)) (l : ℤ) : Prop :=
  (l : ℝ) ∈ Prod.fst '' P ∧ ∃ z : ℤ, upper P l = z

theorem upper_sum (V : Finset (ℤ × ℤ)) {l r : ℤ} (hlr : l ≤ r)
    (hl : integralHeight (latticeHull V) l) (hr : integralHeight (latticeHull V) r) :
    ∑ k ∈ Finset.Ioc l r, rounded (upper (latticeHull V) k) =
      2 * (∫ t in (l : ℝ)..r, upper (latticeHull V) t) +
      upper (latticeHull V) r - upper (latticeHull V) l := by
  have hk := compact_hull V
  have hc := convex_hull V
  have hi (i j : ℤ) (hij : i ≤ j) (h₁ : integralHeight (latticeHull V) i)
      (h₂ : integralHeight (latticeHull V) j) :
      IntervalIntegrable (upper (latticeHull V)) volume i j :=
    integrable_upper hk (by exact_mod_cast hij) (proj_Icc hc h₁.1 h₂.1)
  rcases hlr.eq_or_lt with h|h
  · subst r
    simp
  by_cases hgap : ∀ v ∈ V, (v.1 : ℝ) ∈ Ioo (l : ℝ) r →
      (v.2 : ℝ) ≠ upper (latticeHull V) v.1
  · obtain ⟨_,_,he,_⟩ := upper_linear hl.1 hr.1 (by exact_mod_cast h) hgap
    exact edge_sum h (hi _ _ hlr hl hr) he hl.2 hr.2
  push Not at hgap
  obtain ⟨v,hv,⟨h₁,h₂⟩,he⟩ := hgap
  have hvl : l < v.1 := by exact_mod_cast h₁
  have hvr : v.1 < r := by exact_mod_cast h₂
  have ht : integralHeight (latticeHull V) v.1 := ⟨⟨_,mem_hull hv,rfl⟩,v.2,he.symm⟩
  rw [← Finset.Ioc_union_Ioc_eq_Ioc hvl.le hvr.le,
    Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
    upper_sum V hvl.le hl ht, upper_sum V hvr.le ht hr,
    ← intervalIntegral.integral_add_adjacent_intervals (hi _ _ hvl.le hl ht) (hi _ _ hvr.le ht hr)]
  ring
termination_by (r-l).toNat
decreasing_by all_goals omega

theorem upper_sum_open (V : Finset (ℤ × ℤ)) {l r : ℤ} (hlr : l < r)
    (hl : integralHeight (latticeHull V) l) (hr : integralHeight (latticeHull V) r) :
    ∑ k ∈ Finset.Ioo l r, rounded (upper (latticeHull V) k) =
      2 * (∫ t in (l : ℝ)..r, upper (latticeHull V) t) -
      upper (latticeHull V) r - upper (latticeHull V) l := by
  have h := upper_sum V hlr.le hl hr
  obtain ⟨w,hw⟩ := hr.2
  rw [← Finset.insert_right_Ioo hlr, Finset.sum_insert (by simp), hw, rounded_int] at h
  rw [hw]
  linarith

end AlgebraicLifting.Intersection.Pick

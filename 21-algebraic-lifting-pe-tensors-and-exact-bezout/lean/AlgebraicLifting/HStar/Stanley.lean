import AlgebraicLifting.HStar.Numerator
import AlgebraicLifting.Ehrhart.Relative

/-! Stanley nonnegativity, numerator reciprocity and the volume formula in saturated lattice coordinates. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar
open Ehrhart MixedVolume Finset Polynomial
open scoped Pointwise

open Module MeasureTheory
variable {α ι J : Type} [Fintype ι] [Fintype J]

/-- Compatible expansions for a polytope and its relative interior. -/
structure Expansion (P U : Set (ι → ℝ)) : Prop where
  closed : series P * (1 - PowerSeries.X) ^ (dim P + 1) = (hStar P : PowerSeries ℝ)
  integral : ∀ i, ∃ n : ℕ, (hStar P).coeff i = (n : ℝ)
  reflection : ∀ i ≤ dim P + 1,
    PowerSeries.coeff i (openSeries U * (1 - PowerSeries.X) ^ (dim P + 1)) =
      (hStar P).coeff (dim P + 1 - i)

theorem cone_room [Fintype α] (v : α → ι → ℝ)
    (hi : (interior (convexHull ℝ (Set.range v))).Nonempty) :
    (interior (cone (liftMap v) ∩ {y | 0 < y.1})).Nonempty := by
  obtain ⟨x,hx⟩ := hi
  rw [interior_inter]
  refine ⟨(1,x),(cone_open_slice v one_pos x).mpr (by rw [one_smul]; exact hx),?_⟩
  exact mem_interior_iff_mem_nhds.mpr ((isOpen_lt continuous_const continuous_fst).mem_nhds
    (show (0 : ℝ) < 1 from one_pos))

theorem tiles_volume [LinearOrder α] [Fintype α] {v : α → ι → ℤ} {q : Space ι}
    (hi : (interior (convexHull ℝ (Set.range (embedZ ∘ v)))).Nonempty)
    (hq : q ∈ interior (cone (liftMap (embedZ ∘ v))))
    (hg : transverse (liftMap (embedZ ∘ v)) q) (hp : 0 < q.1) :
    (tiles v q).eval 1 = (Fintype.card ι).factorial *
      volume.real (convexHull ℝ (Set.range (embedZ ∘ v))) := by
  have hn := convexHull_nonempty_iff.mp (hi.mono interior_subset)
  have h (t : ℕ) : (poly v q).eval (t : ℝ) = count (convexHull ℝ (Set.range (embedZ ∘ v))) t := by
    rw [closed_count hq hg hn t,poly,eval_finsetSum,Nat.cast_sum]
    exact sum_congr rfl fun c _ => (frameOf c).eval_closed (hg.2 c) (positive_coord hp c) t
  obtain ⟨hd,hl,_⟩ := top_coefficient ((Set.finite_range _).isCompact_convexHull ℝ)
    (convex_convexHull _ _) hi (poly_degree _ _) h
  have hc : (poly v q).coeff (Fintype.card ι) = volume.real (convexHull ℝ
      (Set.range (embedZ ∘ v))) := by rw [← hd,coeff_natDegree,hl]
  rw [← hc,tiles,poly,eval_finsetSum,finsetSum_coeff,mul_sum]
  exact sum_congr rfl fun c _ => box_volume _ _

variable {P U : Set (ι → ℝ)}

theorem ambient (hP : IntegralHull P) (hi : (interior P).Nonempty) :
    Expansion P (interior P) ∧
    (hStar P).eval 1 = (Fintype.card ι).factorial * volume.real P := by
  obtain ⟨V,hV,rfl⟩ := hP
  rw [Set.image_eq_range] at hi ⊢
  let _ := hV.fintype
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let v := fun z : V => z.val
  let w := embedZ ∘ v
  have hd := full_dim (convex_convexHull _ _) hi
  have hn := convexHull_nonempty_iff.mp (hi.mono interior_subset)
  obtain ⟨q,hq,hg⟩ := exists_transverse (liftMap w) (cone_room w hi)
  rw [interior_inter] at hq
  have hp : 0 < q.1 := interior_subset hq.2
  have he := closed_series (v := v) hq.1 hg hn
  have hh := identify hd he (tiles_degree hp)
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rw [hd,hh]
    exact he
  · rw [hh]
    exact tiles_integral _ _
  · rw [hd,hh]
    intro i hi'
    refine (congrArg (PowerSeries.coeff i) (interior_series hq.1 hg hp)).trans ?_
    rw [Polynomial.coeff_coe]
    exact tiles_reversal hi'
  rw [hh]
  exact tiles_volume hi hq.1 hg hp

omit [Fintype ι] [Fintype J] in
theorem transfer {Q W : Set (J → ℝ)} (hq : Expansion Q W)
    (hd : dim P = dim Q) (hc : ∀ t, count P t = count Q t)
    (ho : ∀ t, 0 < t → count U t = count W t) :
    Expansion P U ∧ hStar P = hStar Q := by
  have he : series P = series Q := by simp only [series,hc]
  have hu : openSeries U = openSeries W := by
    ext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [openSeries]
    simp [openSeries,ho n hn,hn.ne']
  have hh : hStar P = hStar Q := by rw [hStar,hStar,hd,he]
  refine ⟨⟨?_,?_,?_⟩,hh⟩
  · rw [hd,he,hh]
    exact hq.closed
  · rw [hh]
    exact hq.integral
  rw [hd,hu,hh]
  exact hq.reflection

/-- Use any basis of the saturated lattice in the affine span. The chart
transports all counts and computes the lattice-normalized volume. -/
theorem by_basis (hP : IntegralHull P) {a : ι → ℤ} (ha : embedZ a ∈ P)
    (hc : Convex ℝ P) [IsZLattice ℝ (induced (affineSpan ℝ P).direction)]
    (b : Basis J ℤ (induced (affineSpan ℝ P).direction)) :
    Expansion P (intrinsicInterior ℝ P) ∧
    ∃ (Q : Set (J → ℝ)) (L : (J → ℝ) →ₗ[ℝ] (ι → ℝ)),
      IntegralHull Q ∧ (interior Q).Nonempty ∧ Function.Injective L ∧
      (∀ x, L x ∈ standardGrid ι ↔ x ∈ standardGrid J) ∧
      (fun x => L x + embedZ a) '' Q = P ∧
      (hStar P).eval 1 = (dim P).factorial * volume.real Q := by
  have h₀ : embedZ a ∈ standardGrid ι := (mem_standardGrid _).mpr ⟨_,rfl⟩
  obtain ⟨Q,L,hQ,hne,hi,hL,hr,he⟩ :=
    affine_chart hP ⟨_,ha⟩ (subset_affineSpan _ _ ha) h₀ hc b
  obtain ⟨hq,hv⟩ := ambient hQ hne
  have hdim : dim P = Fintype.card J := by
    rw [dim,← direction_affineSpan]
    exact finrank_eq_card_basis (b.ofZLatticeBasis ℝ _)
  have hconv : Convex ℝ Q := by obtain ⟨_,_,rfl⟩ := hQ; exact convex_convexHull _ _
  have hd := hdim.trans (full_dim hconv hne).symm
  have hcounts (t : ℕ) : count P t = count Q t := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [count_zero ⟨_,ha⟩,count_zero (hne.mono interior_subset)]
    rw [← hr,embed_count L hi hL h₀ _ ht]
  obtain ⟨hs,hh⟩ := transfer (U := intrinsicInterior ℝ P) hq hd hcounts
    (fun t ht => by rw [← he,embed_count L hi hL h₀ _ ht])
  exact ⟨hs,Q,L,hQ,hne,hi,hL,hr,by rw [hh,hdim,hv]⟩

theorem relative (hP : IntegralHull P) (hne : P.Nonempty) :
    Expansion P (intrinsicInterior ℝ P) := by
  obtain ⟨V,hV,rfl⟩ := hP
  obtain ⟨a,ha⟩ := Set.image_nonempty.mp (convexHull_nonempty_iff.mp hne)
  let _ := integral_direction ha
  exact (by_basis ⟨V,hV,rfl⟩ (subset_convexHull ℝ _ (Set.mem_image_of_mem _ ha))
    (convex_convexHull _ _) (Free.chooseBasis ℤ _)).1

theorem generating_function (hP : IntegralHull P) (hne : P.Nonempty) :
    (1 - PowerSeries.X) ^ (dim P + 1) * series P = (hStar P : PowerSeries ℝ) := by
  rw [mul_comm]
  exact (relative hP hne).closed

theorem stanley (hP : IntegralHull P) (hne : P.Nonempty) (i : ℕ) :
    0 ≤ (hStar P).coeff i := by
  obtain ⟨n,hn⟩ := (relative hP hne).integral i
  rw [hn]
  exact Nat.cast_nonneg _

theorem coeff_zero (hP : IntegralHull P) (hne : P.Nonempty) :
    (hStar P).coeff 0 = 1 := by
  rw [← Polynomial.coeff_coe,← (relative hP hne).closed,PowerSeries.coeff_zero_eq_constantCoeff]
  simp [series,count_zero hne]

theorem coeff_one (hP : IntegralHull P) (hne : P.Nonempty) :
    (hStar P).coeff 1 = (count P 1 : ℝ) - (dim P + 1) := by
  rw [← Polynomial.coeff_coe,← (relative hP hne).closed,PowerSeries.coeff_one_mul,
    PowerSeries.coeff_one_pow]
  simp [series,PowerSeries.coeff_one,count_zero hne,sub_eq_add_neg]

theorem coeff_top (hP : IntegralHull P) (hne : P.Nonempty) :
    (hStar P).coeff (dim P) = count (intrinsicInterior ℝ P) 1 := by
  have he := (relative hP hne).reflection 1 (Nat.le_add_left _ _)
  simpa [openSeries,PowerSeries.coeff_one_mul] using he.symm

omit [Fintype ι] in
theorem sum_formula (P : Set (ι → ℝ)) :
    ∑ i ∈ range (dim P + 1), (hStar P).coeff i = (hStar P).eval 1 := by
  simp [eval_eq_sum_range' (Nat.lt_succ_of_le (degree P)) 1]

theorem sum_volume (hP : IntegralHull P) (hi : (interior P).Nonempty) :
    ∑ i ∈ range (dim P + 1), (hStar P).coeff i =
      (Fintype.card ι).factorial * volume.real P :=
  (sum_formula P).trans (ambient hP hi).2

end AlgebraicLifting.HStar

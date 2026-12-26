import AlgebraicLifting.Ehrhart.Series

/-! The intrinsic numerator and its expression as a sum over the boxes of a pulling triangulation. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar
open Ehrhart MixedVolume Finset Polynomial
open scoped Pointwise

variable {ι : Type} [Fintype ι]

def dim (P : Set (ι → ℝ)) := Module.finrank ℝ (vectorSpan ℝ P)

def series (P : Set (ι → ℝ)) := PowerSeries.mk fun t => (count P t : ℝ)

def openSeries (P : Set (ι → ℝ)) :=
  PowerSeries.mk fun t => if t = 0 then 0 else (count P t : ℝ)

/-- Truncating the product gives a canonical polynomial even before proving
that its power series tail is identically zero. -/
def hStar (P : Set (ι → ℝ)) : ℝ[X] :=
  PowerSeries.trunc (dim P + 1) (series P * (1 - PowerSeries.X) ^ (dim P + 1))

omit [Fintype ι] in
theorem degree (P : Set (ι → ℝ)) : (hStar P).natDegree ≤ dim P :=
  Nat.le_of_lt_succ (PowerSeries.natDegree_trunc_lt _ _)

theorem full_dim {P : Set (ι → ℝ)} (hc : Convex ℝ P) (hi : (interior P).Nonempty) :
    dim P = Fintype.card ι := by
  rw [dim,← direction_affineSpan,hc.interior_nonempty_iff_affineSpan_eq_top.mp hi,
    AffineSubspace.direction_top,finrank_top,Module.finrank_pi]

omit [Fintype ι] in
theorem identify {P : Set (ι → ℝ)} {m : ℕ} {p : ℝ[X]} (hd : dim P = m)
    (he : series P * (1 - PowerSeries.X) ^ (m + 1) = (p : PowerSeries ℝ))
    (hp : p.natDegree ≤ m) : hStar P = p := by
  rw [hStar,hd,he]
  ext i
  rw [PowerSeries.coeff_trunc,Polynomial.coeff_coe]
  split
  · rfl
  exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

section Frames
variable {β : Type} [Fintype β] (F : Frame β ι) (v : β → ℝ)

theorem box_integral (i : ℕ) : ∃ n : ℕ, (F.numerator v).coeff i = (n : ℝ) := by
  refine ⟨∑ y : F.Box v, if i = y.val.1.toNat then 1 else 0,?_⟩
  simp only [Frame.numerator,finsetSum_coeff,coeff_X_pow,Nat.cast_sum,Nat.cast_ite,
    Nat.cast_one,Nat.cast_zero]

theorem box_reversal {i : ℕ} (hi : i ≤ Fintype.card ι + 1) :
    (F.numerator (-v)).coeff i = (F.numerator v).coeff (Fintype.card ι + 1 - i) := by
  rw [Frame.numerator,Frame.numerator,finsetSum_coeff,finsetSum_coeff]
  symm
  apply Fintype.sum_equiv (F.opposite v)
  intro y
  have hy := F.box_nonneg y
  have hz := F.box_nonneg (F.opposite v y)
  rw [F.opposite_height] at hz
  rw [coeff_X_pow,coeff_X_pow,F.opposite_height]
  split_ifs <;> first | rfl | omega

theorem shell_top (m : ℕ) (h : ℤ) : (shell m h).coeff m = (m.factorial : ℝ)⁻¹ := by
  let p := (descPochhammer ℝ m).comp (X + C ((m : ℝ) - h))
  have hp : p.Monic := (monic_descPochhammer ℝ m).comp (monic_X_add_C _)
    (by rw [natDegree_X_add_C]; exact one_ne_zero)
  have hd : p.natDegree = m := by
    rw [show p = _ from rfl,natDegree_comp,descPochhammer_natDegree,natDegree_X_add_C,mul_one]
  have hc : p.coeff m = 1 := hd ▸ (show p.coeff p.natDegree = 1 from hp)
  rw [shell,coeff_mul_C,hc,one_mul]

theorem box_volume :
    (F.numerator v).eval 1 =
      (Fintype.card ι).factorial * (F.poly v).coeff (Fintype.card ι) := by
  rw [Frame.numerator,Frame.poly,eval_finsetSum,finsetSum_coeff,mul_sum]
  apply sum_congr rfl
  intro y _
  rw [eval_pow,eval_X,one_pow,shell_top,mul_inv_cancel₀ (by positivity)]

end Frames

variable {α : Type} [LinearOrder α] [Fintype α] {v : α → ι → ℤ} {q : Space ι}

def tiles (v : α → ι → ℤ) (q : Space ι) : ℝ[X] :=
  ∑ c : LCells v, (frameOf c).numerator (coords c q)

theorem positive_coord (hp : 0 < q.1) (c : LCells v) : ∃ i, 0 < coords c q i := by
  by_contra! h
  have hh : (∑ i, (frameOf c).coord q i) ≤ 0 := sum_nonpos fun i _ => h i
  rw [(frameOf c).height] at hh
  exact hp.not_ge hh

theorem tiles_degree (hp : 0 < q.1) : (tiles v q).natDegree ≤ Fintype.card ι :=
  natDegree_sum_le_of_forall_le _ _ fun c _ => (frameOf c).numerator_degree (positive_coord hp c)

theorem tiles_reversal {i : ℕ} (hi : i ≤ Fintype.card ι + 1) :
    (tiles v (-q)).coeff i = (tiles v q).coeff (Fintype.card ι + 1 - i) := by
  rw [tiles,tiles,finsetSum_coeff,finsetSum_coeff]
  apply sum_congr rfl
  intro c _
  rw [map_neg]
  exact box_reversal _ _ hi

theorem tiles_integral (v : α → ι → ℤ) (q : Space ι) (i : ℕ) :
    ∃ n : ℕ, (tiles v q).coeff i = (n : ℝ) := by
  choose n hn using fun c : LCells v => box_integral (frameOf c) (coords c q) i
  exact ⟨∑ c, n c,by rw [tiles,finsetSum_coeff,Nat.cast_sum]; exact sum_congr rfl fun c _ => hn c⟩

def localSeries (q : Space ι) (c : LCells v) :=
  PowerSeries.mk (fun t => (Nat.card ((frameOf c).Slice (coords c q) t) : ℝ))

theorem aggregate (hg : transverse (liftMap (embedZ ∘ v)) q) (U : Finset (LCells v)) :
    (∑ c ∈ U, localSeries q c) * (1 - PowerSeries.X) ^ (Fintype.card ι + 1) =
      ((∑ c ∈ U, (frameOf c).numerator (coords c q) : ℝ[X]) : PowerSeries ℝ) := by
  rw [sum_mul]
  change _ = Polynomial.coeToPowerSeries.ringHom _
  rw [map_sum]
  exact sum_congr rfl fun c _ => (frameOf c).slice_series (hg.2 c)

theorem closed_count (hq : q ∈ interior (cone (liftMap (embedZ ∘ v))))
    (hg : transverse (liftMap (embedZ ∘ v)) q)
    (hn : (Set.range (embedZ ∘ v)).Nonempty) (t : ℕ) :
    count (convexHull ℝ (Set.range (embedZ ∘ v))) t =
      ∑ c : LCells v, Nat.card ((frameOf c).Slice (coords c q) t) :=
  count_partition hg t _ fun z =>
    (cone_slice _ (Nat.cast_nonneg t) hn (embedZ z)).symm.trans
      (closed_partition (compact_lifts _) hq hg _)

theorem closed_series (hq : q ∈ interior (cone (liftMap (embedZ ∘ v))))
    (hg : transverse (liftMap (embedZ ∘ v)) q) (hn : (Set.range (embedZ ∘ v)).Nonempty) :
    series (convexHull ℝ (Set.range (embedZ ∘ v))) * (1 - PowerSeries.X) ^ (Fintype.card ι + 1) =
      (tiles v q : PowerSeries ℝ) := by
  refine Eq.trans ?_ (aggregate hg univ)
  congr 1
  ext t
  rw [series,PowerSeries.coeff_mk,closed_count hq hg hn t,Nat.cast_sum,map_sum]
  exact sum_congr rfl fun _ _ => by rw [localSeries,PowerSeries.coeff_mk]

theorem interior_series (hq : q ∈ interior (cone (liftMap (embedZ ∘ v))))
    (hg : transverse (liftMap (embedZ ∘ v)) q) (hp : 0 < q.1) :
    openSeries (interior (convexHull ℝ (Set.range (embedZ ∘ v)))) *
      (1 - PowerSeries.X) ^ (Fintype.card ι + 1) = (tiles v (-q) : PowerSeries ℝ) := by
  refine Eq.trans ?_ (aggregate hg.neg univ)
  congr 1
  ext t
  rw [openSeries,PowerSeries.coeff_mk,map_sum]
  rcases Nat.eq_zero_or_pos t with rfl|ht
  · rw [ite_eq_left rfl]
    symm
    apply sum_eq_zero
    intro c _
    have : IsEmpty ((frameOf c).Slice (coords c (-q)) 0) := by
      constructor
      rintro ⟨y,hy,hs⟩
      obtain ⟨i,hi⟩ := positive_coord hp c
      have he : ∑ j, (frameOf c).coord (castGrid y) j = 0 := by
        rw [(frameOf c).height]
        change (y.1 : ℝ) = 0
        simp [hy]
      have hz := (sum_eq_zero_iff_of_nonneg (fun j _ => (hs j).1)).mp he i (mem_univ _)
      have h := (hs i).2 hz
      rw [map_neg,Pi.neg_apply] at h
      exact hi.not_ge (neg_pos.mp h).le
    rw [localSeries,PowerSeries.coeff_mk,(Nat.card_eq_zero.mpr (.inl this)),Nat.cast_zero]
  rw [ite_eq_right ht.ne',count_partition hg.neg t _ (fun z =>
    (cone_open_slice _ (Nat.cast_pos.mpr ht) (embedZ z)).symm.trans
      (interior_partition (compact_lifts _) hq hg _)),Nat.cast_sum]
  exact sum_congr rfl fun _ _ => by rw [localSeries,PowerSeries.coeff_mk]

end AlgebraicLifting.HStar

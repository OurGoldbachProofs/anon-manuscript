import AlgebraicLifting.MixedVolume.LocalIndependence
import AlgebraicLifting.MixedVolume.LocalInterpolation

/-! # Bézout bounds with local intersection multiplicities -/
noncomputable section
namespace AlgebraicLifting.MixedVolume

open MvPolynomial Finset AlgebraicLifting.Core.Simplex
variable {K S ι : Type} [Field K] [Fintype ι]

/-- A constant row is impossible at an isolated zero of a square system. -/
theorem IsIsolatedZero.positive_degree {f : ι → MvPolynomial ι K} {x : ι → K}
    (h : IsIsolatedZero f x) (w : ι → ℕ) (hw : ∀ i, 0 < w i) (i : ι) :
    0 < weightedTotalDegree w (f i) := by
  classical
  by_contra! hz
  have hconst : f i = C ((f i).coeff 0) := by
    apply MvPolynomial.ext
    intro e
    by_cases he : 0 = e
    · simp [← he]
    simp only [coeff_C,he,↓reduceIte]
    apply notMem_support_iff.mp
    intro hm
    apply he
    ext j
    exact (Nat.eq_zero_of_le_zero ((Finsupp.le_weight w (hw j).ne' _).trans
      ((le_weightedTotalDegree w hm).trans hz))).symm
  have h0 := h.1 i
  rw [hconst,eval_C] at h0
  let φ := algebraMap (MvPolynomial ι K) (pointRing x)
  have hm : (0 : pointRing x) ∈ (univ : Finset ι).toList.map (fun j => φ (f j)) :=
    List.mem_map.mpr ⟨i,by simp,by rw [hconst,h0,map_zero,map_zero]⟩
  have hr := IsLocalRing.isRegular_of_perm h.regular (List.perm_cons_erase hm)
  rw [RingTheory.Sequence.isRegular_cons_iff] at hr
  exact zero_ne_one (hr.1 (show (0 : pointRing x) • (0 : pointRing x) = 0 • (1 : pointRing x)
    by simp))

/-- Joint multiplicity, with exact positive weights and no rounding.
All points are rational over the chosen field. Other components may have
positive dimension. -/
theorem weighted_multiplicity_family [Fintype S] (f : ι → MvPolynomial ι K)
    (w D : ι → ℕ) (hw : ∀ i, 0 < w i)
    (hd : ∀ i, weightedTotalDegree w (f i) ≤ D i)
    (x : S → ι → K) (hx : Function.Injective x) (h : ∀ s, IsIsolatedZero f (x s)) :
    (∑ s, multiplicity f (x s)) * ∏ j, w j ≤ ∏ i, D i := by
  classical
  cases isEmpty_or_nonempty S with
  | inl hS => simp
  | inr hS =>
    obtain ⟨u⟩ := hS
    have hD (i) : 0 < D i := ((h u).positive_degree w hw i).trans_le (hd i)
    obtain ⟨p,hp⟩ := localInterpolation_basis f x hx h
    let r := univ.sup fun b => weightedTotalDegree w (p b)
    apply AlgebraicLifting.Core.Simplex.compare w D hw hD _ r
    intro N
    let _ := finite D hD N
    let _ := Fintype.ofFinite (Points D N)
    have hi := parameter_independent f x h p hp
      (fun a : Points D N => a.val) Subtype.val_injective
    have hle := space_bound w hw (N+r) _ hi (by
      intro z
      rw [Nat.add_comm]
      exact product_bound w _ _
        (le_sup (f := fun b => weightedTotalDegree w (p b)) (mem_univ z.1))
        ((mon_bound w D f hd z.2.val).trans z.2.property))
    simpa only [count, Nat.card_eq_fintype_card, Fintype.card_prod,Fintype.card_fin] using hle

/-- Weighted Bézout counting the lengths of the local quotient rings. -/
theorem weightedMultiplicityBezout (f : ι → MvPolynomial ι K)
    (w D : ι → ℕ) (hw : ∀ i, 0 < w i)
    (hd : ∀ i, weightedTotalDegree w (f i) ≤ D i)
    (Z : Finset (ι → K)) (h : ∀ x ∈ Z, IsIsolatedZero f x) :
    (∑ x ∈ Z, multiplicity f x) * ∏ j, w j ≤ ∏ i, D i := by
  rw [← Finset.sum_attach Z (multiplicity f)]
  exact weighted_multiplicity_family f w D hw hd
    (fun x : Z => x.val) Subtype.val_injective (fun x => h _ x.property)

/-- The ordinary degree product bound, valid also for singular isolated points. -/
theorem multiplicityBezout (f : ι → MvPolynomial ι K)
    (D : ι → ℕ) (hd : ∀ i, (f i).totalDegree ≤ D i)
    (Z : Finset (ι → K)) (h : ∀ x ∈ Z, IsIsolatedZero f x) :
    ∑ x ∈ Z, multiplicity f x ≤ ∏ i, D i := by
  simpa using weightedMultiplicityBezout f 1 D (fun _ => Nat.zero_lt_one)
    (fun i => by simpa only [weightedTotalDegree_one] using hd i) Z h

end AlgebraicLifting.MixedVolume

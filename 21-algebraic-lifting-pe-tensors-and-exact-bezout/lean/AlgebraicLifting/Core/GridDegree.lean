import AlgebraicLifting.Core.GenericSystem
import AlgebraicLifting.Core.CoordinateField

/-!
# Counting grid points on a locally closed locus

The grid polynomials furnish r rows. The original equations furnish the
other free rows. When both lists have active entries, every free row
contributes one relation. If the original list vanishes, the dimension
bound suffices. If the grid list vanishes, the point is already rational.
-/
noncomputable section
namespace AlgebraicLifting.Core
open MvPolynomial IntermediateField Finset

/-- Grid inequality on a coordinate slice, with an open condition. The guard
discards components and is not charged to the degrees. -/
theorem gridDegreeBound {K : Type} [Field K] :
  ∀ {A B C S : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype S]
    (f : B → MvPolynomial A K) (g : C → MvPolynomial A K) (s : Finset A)
    (w : ↥s → K) (D r : ℕ), 0 < D → r ≤ Fintype.card A - s.card →
    (∀ b, (f b).totalDegree ≤ D) →
    (∀ (E : Type) [Field E] [Algebra K E] (t : A → E), adjoin K (Set.range t) = ⊤ →
      (∀ i : ↥s, t i.val = algebraMap K E (w i)) →
      (∀ b, aeval t (f b) = 0) → (∃ c, aeval t (g c) ≠ 0) → Algebra.trdeg K E ≤ r) →
    ∀ (V : Finset K) (x : S → A → K), Function.Injective x →
      (∀ a i, x a i ∈ V) → (∀ a (i : ↥s), x a i.val = w i) →
      (∀ a b, eval (x a) (f b) = 0) → (∀ a, ∃ c, eval (x a) (g c) ≠ 0) →
      Fintype.card S ≤ D ^ (Fintype.card A - s.card - r) * V.card ^ r := by
  classical
  intro A B C' S _ _ _ _ f g s w D r _ hr hd hdim V x hx hv hw hz ho
  obtain ⟨W,hW,hcard⟩ := exists_subset_card_eq (s := sᶜ) (n := r) (by rwa [card_compl])
  let z (i : A) := if h : i ∈ s then w ⟨i,h⟩ else 0
  let fixed (i : A) : MvPolynomial A K := X i - C (z i)
  let grid (j : A) : MvPolynomial A K := ∏ c ∈ V, (X j - C c)
  let F (i : A) : B ⊕ A → MvPolynomial A K :=
    Sum.elim (fun b => if i ∈ W then 0 else f b) (fun j => if i ∈ W then grid j else 0)
  let d (i) := if i ∈ s then 1 else if i ∈ W then V.card else D
  have hprod : ∏ i, d i = D ^ (Fintype.card A - s.card - r) * V.card ^ r := by
    rw [← prod_sdiff (subset_univ s),show univ \ s = sᶜ from rfl,← prod_sdiff hW]
    have hs : ∏ i ∈ s, d i = 1 := prod_eq_one fun i hi => by simp [d,hi]
    have ha : ∏ i ∈ W, d i = V.card ^ W.card := by
      rw [← prod_const]
      exact prod_congr rfl fun i hi => by simp [d,mem_compl.mp (hW hi),hi]
    have hb : ∏ i ∈ sᶜ \ W, d i = D ^ (sᶜ \ W).card := by
      rw [← prod_const]
      exact prod_congr rfl fun i hi => by
        obtain ⟨h,h'⟩ := mem_sdiff.mp hi
        simp [d,mem_compl.mp h,h']
    rw [hs,mul_one,ha,hb,card_sdiff_of_subset hW,card_compl,hcard]
  rw [← hprod]
  apply activeBound s fixed F d _ _ x hx
  · intro u
    constructor
    · intro i h
      simp [fixed,z,h,hw u ⟨i,h⟩]
    · intro i _
      rintro (b|j)
      · simp [F,apply_ite (eval (x u)),hz u]
      · have he : eval (x u) (grid j) = 0 := by
          unfold grid
          rw [map_prod]
          exact prod_eq_zero (hv u j) (by simp)
        simp [F,apply_ite (eval (x u)),he]
  · intro u E _ _ t ht hsp
    have hf (i : ↥s) : t i.val = algebraMap K E (w i) := by
      simpa [fixed,z,i.property,sub_eq_zero] using ht i.val i.property
    by_cases hgrid : ∀ j, aeval t (grid j) = 0
    · refine ⟨∅,by simp,?_⟩
      have hc (i : ↥(univ : Finset A)) : ∃ c : K, t i.val = algebraMap K E c := by
        have h := hgrid i.val
        unfold grid at h
        rw [map_prod,prod_eq_zero_iff] at h
        obtain ⟨c,_,hc⟩ := h
        exact ⟨c,by simpa [sub_eq_zero] using hc⟩
      simpa using trdeg_free univ t hc
    push Not at hgrid
    obtain ⟨j,hj⟩ := hgrid
    by_cases hzero : ∀ b, aeval t (f b) = 0
    · refine ⟨W,fun i hi => ⟨mem_compl.mp (hW hi),.inr j,by simpa [F,hi] using hj⟩,?_⟩
      rw [hcard]
      obtain ⟨c,hc⟩ := ho u
      exact hdim _ (coords K t) (coords_generate K t)
        (fun i => Subtype.ext (hf i)) (fun b => (coords_zero t _).mpr (hzero b))
        ⟨c,fun e => hc (hsp _ ((coords_zero t _).mp e))⟩
    push Not at hzero
    obtain ⟨b,hb⟩ := hzero
    refine ⟨sᶜ,fun i hi => ⟨mem_compl.mp hi,?_⟩,?_⟩
    · by_cases h : i ∈ W
      · exact ⟨.inr j,by simpa [F,h] using hj⟩
      exact ⟨.inl b,by simpa [F,h] using hb⟩
    · rw [card_compl]
      exact trdeg_free s t (fun i => ⟨_,hf i⟩)
  · intro i hi
    exact (totalDegree_sub _ _).trans (by simp [d,hi])
  · intro i hi
    have hg (j) : (grid j).totalDegree ≤ V.card := by
      refine (totalDegree_finsetProd _ _).trans ?_
      simpa using sum_le_sum (s := V) fun c _ =>
        ((totalDegree_sub (X j) (C c)).trans (by simp : _ ≤ 1))
    rintro (b|j) <;> by_cases h : i ∈ W <;> simp [F,d,hi,h,hd,hg]

end AlgebraicLifting.Core

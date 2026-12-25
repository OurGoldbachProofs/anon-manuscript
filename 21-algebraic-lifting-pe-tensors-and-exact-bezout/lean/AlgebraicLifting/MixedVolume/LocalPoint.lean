import AlgebraicLifting.Core.Isolation
import AlgebraicLifting.MixedVolume.LocalSequence

/-! # Regular parameters at an isolated rational point -/
noncomputable section
namespace AlgebraicLifting.MixedVolume

open MvPolynomial AlgebraicLifting.Core IsLocalRing RingTheory.Sequence
open scoped Pointwise

variable {K ι : Type} [Field K]

abbrev pointIdeal (x : ι → K) : Ideal (MvPolynomial ι K) := RingHom.ker (eval x)

instance pointIdeal_prime (x : ι → K) : (pointIdeal x).IsPrime := RingHom.ker_isPrime _

abbrev pointRing (x : ι → K) := Localization.AtPrime (pointIdeal x)

def equationIdeal (f : ι → MvPolynomial ι K) (x : ι → K) : Ideal (pointRing x) :=
  Ideal.map (algebraMap _ _) (Ideal.span (Set.range f))

/-- Isolation in the affine fiber. No smaller prime through the point contains all rows. -/
def IsIsolatedZero (f : ι → MvPolynomial ι K) (x : ι → K) : Prop :=
  (∀ i, eval x (f i) = 0) ∧
    ∀ P : Ideal (MvPolynomial ι K), P.IsPrime → (∀ i, f i ∈ P) →
      P ≤ pointIdeal x → P = pointIdeal x

theorem isolated_of_generic (f : ι → MvPolynomial ι K) (x : ι → K)
    (hz : ∀ i, eval x (f i) = 0)
    (hi : ∀ (E : Type) [Field E] [Algebra K E] (t : ι → E),
      IntermediateField.adjoin K (Set.range t) = ⊤ → (∀ i, aeval t (f i) = 0) →
      (∀ a : MvPolynomial ι K, aeval t a = 0 → eval x a = 0) → Algebra.IsAlgebraic K E) :
    IsIsolatedZero f x := by
  refine ⟨hz, ?_⟩
  intro P hP hf hx
  have ha := hi _ (primeCoordinates P)
    (primeCoordinates_generate P fun i => IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))
    (fun i => (primeCoordinates_zero_iff P _).mpr (hf i))
    (fun _ h => hx ((primeCoordinates_zero_iff P _).mp h))
  exact (prime_maximal_of_algebraic P ha).eq_of_le (RingHom.ker_isPrime _).ne_top hx

theorem IsIsolatedZero.le_maximal {f : ι → MvPolynomial ι K} {x : ι → K}
    (h : IsIsolatedZero f x) : equationIdeal f x ≤ maximalIdeal (pointRing x) := by
  rw [equationIdeal, ← IsLocalization.AtPrime.map_eq_maximalIdeal (pointIdeal x)]
  apply Ideal.map_mono
  exact Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact h.1 i)

theorem IsIsolatedZero.radical {f : ι → MvPolynomial ι K} {x : ι → K}
    (h : IsIsolatedZero f x) :
    (equationIdeal f x).radical = maximalIdeal (pointRing x) := by
  refine le_antisymm ?_ ?_
  · exact (Ideal.radical_mono h.le_maximal).trans (Ideal.IsPrime.radical (by infer_instance)).le
  rw [Ideal.radical_eq_sInf]
  apply le_sInf
  rintro J ⟨hle,hp⟩
  let P := J.under (MvPolynomial ι K)
  have he : P = pointIdeal x := by
    apply h.2 _ (Ideal.comap_isPrime _ _)
    · intro i
      exact (Ideal.map_le_iff_le_comap.mp hle) (Ideal.subset_span (Set.mem_range_self i))
    · exact (Ideal.comap_mono (le_maximalIdeal hp.ne_top)).trans
        (IsLocalization.AtPrime.under_maximalIdeal (pointRing x) (pointIdeal x)).le
  unfold P at he
  rw [← IsLocalization.map_under (pointIdeal x).primeCompl _ J, he,
    IsLocalization.AtPrime.map_eq_maximalIdeal]

theorem freeze_kernel (x : ι → K) (l : List ι) :
    Ideal.ofList (l.map fun i => X i - C (x i)) =
      RingHom.ker (freezeMap x (by classical exact l.toFinset)) := by
  classical
  let J := Ideal.ofList (l.map fun i => X i - C (x i))
  let g := freezeMap x l.toFinset
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    simp [RingHom.mem_ker,freezeMap_X,freezeMap_C,hi]
  · have hd (f : MvPolynomial ι K) : f - g f ∈ J := by
      induction f using MvPolynomial.induction_on with
      | C c => simp [g,freezeMap_C]
      | add a b ha hb =>
        rw [map_add, add_sub_add_comm]
        exact J.add_mem ha hb
      | mul_X a i ha =>
        have hX : X i - g (X i) ∈ J := by
          by_cases hi : i ∈ l
          · simp only [g, freezeMap_X, List.mem_toFinset,hi,↓reduceIte]
            exact Ideal.subset_span (List.mem_map.mpr ⟨i,hi,rfl⟩)
          · simp [g,freezeMap_X, hi]
        rw [map_mul, show a * X i - g a * g (X i) =
          (a - g a) * X i + g a * (X i - g (X i)) by ring]
        exact J.add_mem (J.mul_mem_right _ ha) (J.mul_mem_left _ hX)
    intro f hf
    have he : g f = 0 := hf
    simpa only [he,sub_zero] using hd f

theorem freeze_step (x : ι → K) (l : List ι) (i : ι) (hi : i ∉ l) :
    let φ := algebraMap (MvPolynomial ι K) (pointRing x)
    let J := Ideal.ofList (l.map fun j => φ (X j - C (x j)))
    IsSMulRegular (pointRing x ⧸ J • (⊤ : Ideal (pointRing x))) (φ (X i - C (x i))) := by
  classical
  intro φ J
  let P := RingHom.ker (freezeMap x l.toFinset)
  have hP : P.IsPrime := RingHom.ker_isPrime _
  have hle : P ≤ pointIdeal x := by
    unfold P
    rw [← freeze_kernel]
    apply Ideal.span_le.mpr
    intro a ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
    simp [pointIdeal,RingHom.mem_ker]
  have hdis : Disjoint ((pointIdeal x).primeCompl : Set (MvPolynomial ι K)) ↑P :=
    Set.disjoint_left.mpr fun _ ha hb => ha (hle hb)
  have he : J = Ideal.map φ P := by
    unfold P
    rw [← freeze_kernel, Ideal.map_ofList,List.map_map]
    rfl
  have hp : J.IsPrime := he.symm ▸
    IsLocalization.isPrime_of_isPrime_disjoint (pointIdeal x).primeCompl _ P hP hdis
  have hne : φ (X i - C (x i)) ∉ J := by
    intro h
    have hn : X i - C (x i) ∈ J.under (MvPolynomial ι K) := h
    rw [he, IsLocalization.under_map_of_isPrime_disjoint (pointIdeal x).primeCompl _ hP hdis] at hn
    simp only [P, RingHom.mem_ker, map_sub,freezeMap_X,freezeMap_C,List.mem_toFinset,hi,
      ↓reduceIte,sub_eq_zero] at hn
    have he' := congrArg totalDegree hn
    simp at he'
  rw [Ideal.smul_eq_mul,Ideal.mul_top]
  intro a b hab
  obtain ⟨a,rfl⟩ := Submodule.mkQ_surjective J a
  obtain ⟨b,rfl⟩ := Submodule.mkQ_surjective J b
  change φ (X i - C (x i)) • J.mkQ a = φ (X i - C (x i)) • J.mkQ b at hab
  rw [← map_smul,← map_smul,← sub_eq_zero,← map_sub] at hab
  change J.mkQ (φ (X i - C (x i)) * a - φ (X i - C (x i)) * b) = 0 at hab
  rw [← mul_sub] at hab
  exact (Submodule.Quotient.eq J).mpr ((hp.mem_or_mem
    ((Submodule.Quotient.mk_eq_zero J).mp hab)).resolve_left hne)

variable [Fintype ι]

theorem depth_coordinates (x : ι → K) :
    (Fintype.card ι : ℕ∞) ≤ depth (ModuleCat.of (pointRing x) (pointRing x)) := by
  classical
  let φ := algebraMap (MvPolynomial ι K) (pointRing x)
  let l := (Finset.univ : Finset ι).toList
  let d := fun i => φ (X i - C (x i))
  have hm (a) (ha : a ∈ l.map d) : a ∈ maximalIdeal (pointRing x) := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (pointIdeal x)]
    exact Ideal.mem_map_of_mem _ (by simp [pointIdeal, RingHom.mem_ker])
  rw [depth_eq_sSup_length_isRegular]
  refine le_sSup ⟨l.map d, ?_, hm, by simp [l]⟩
  apply RingTheory.Sequence.IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal _ hm
  constructor
  intro i hi
  rw [← List.map_take, List.getElem_map]
  apply freeze_step
  intro hh
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hh
  rw [List.getElem_take] at he
  have hn : l.Nodup := Finset.nodup_toList _
  have := hn.getElem_inj_iff.mp he
  simp only [List.length_take] at hj
  omega

theorem equationIdeal_eq (f : ι → MvPolynomial ι K) (x : ι → K) :
    equationIdeal f x = Ideal.ofList ((Finset.univ : Finset ι).toList.map fun i =>
      algebraMap _ (pointRing x) (f i)) := by
  rw [equationIdeal, Ideal.map_span]
  apply congrArg Ideal.span
  ext z
  simp [Set.image,Set.mem_range]

theorem IsIsolatedZero.regular {f : ι → MvPolynomial ι K} {x : ι → K}
    (h : IsIsolatedZero f x) :
    RingTheory.Sequence.IsRegular (pointRing x) ((Finset.univ : Finset ι).toList.map fun i =>
      algebraMap _ (pointRing x) (f i)) := by
  apply regular_of_depth
  · intro a ha
    apply h.le_maximal
    rw [equationIdeal_eq]
    exact Ideal.subset_span ha
  · intro a ha
    rw [← h.radical] at ha
    obtain ⟨k,hk⟩ := ha
    exact ⟨k,a^k,by rwa [← equationIdeal_eq], fun _ => rfl⟩
  · simpa using depth_coordinates x

end AlgebraicLifting.MixedVolume

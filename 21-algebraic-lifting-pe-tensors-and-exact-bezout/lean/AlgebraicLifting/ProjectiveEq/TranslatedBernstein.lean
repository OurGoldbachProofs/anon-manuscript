import AlgebraicLifting.ProjectiveEq.DimensionZero
import AlgebraicLifting.ProjectiveEq.Shift
import AlgebraicLifting.Intersection.BernsteinEquality

/-! A translation of a covering chart with no coordinate-boundary solutions satisfies Bernstein’s condition. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.ProjectiveEq

open MvPolynomial MixedVolume Intersection Projective Finset

variable {ι β K : Type} [Field K] [Fintype ι] [Fintype β] [DecidableEq β]
  {τ : ι → β} {f : ι → MvPolynomial (β ⊕ ι) K} {d : ι → β → ℕ}
  {a c x : β ⊕ ι → K}

def Avoids (τ : ι → β) (f : ι → MvPolynomial (β ⊕ ι) K) (a c : β ⊕ ι → K) : Prop :=
  ∀ y, (∀ k, eval y (chartRows (Sum.elim id τ) f a k) = 0) → ∀ i, y i ≠ c i

theorem Covers.translate [IsAlgClosed K] (ha : Covers τ f a)
    (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i)) :
    ∃ c, Avoids τ f a c := by
  choose c hc using fun i => ((ha.chart_finite hf).image fun y => y i).exists_notMem
  exact ⟨c, fun y hy i h => hc i ⟨y,hy,h⟩⟩

variable {w : β ⊕ ι → ℤ} {b : β → ℤ}

theorem limit_nonzero (h : Minima (Sum.elim id τ) w b) (hx : ∀ i, x i ≠ 0)
    (hc : ∀ j, chartSum (Sum.elim id τ) a (limitPoint (Sum.elim id τ) w b c x) j =
      if b j = 0 then 1 else 0) (j : β) :
    ∃ i, Sum.elim id τ i = j ∧ limitPoint (Sum.elim id τ) w b c x i ≠ 0 := by
  by_cases hj : b j = 0
  · by_contra! hn
    have he := hc j
    rw [ite_eq_left hj,chartSum,sum_eq_zero] at he
    · exact zero_ne_one he
    intro i _
    by_cases hi : Sum.elim id τ i = j
    · rw [hn i hi,mul_zero]
    simp [blockWeight,hi]
  obtain ⟨i,hi,he⟩ := h.2.2 j hj
  exact ⟨i,hi,by simp [limitPoint,hi,he,hj,hx]⟩

theorem no_limit (ha : Covers τ f a) (hc : Avoids τ f a c)
    (h : Minima (Sum.elim id τ) w b) (hx : ∀ i, x i ≠ 0)
    (hn : ∀ j, chartSum (Sum.elim id τ) a (limitPoint (Sum.elim id τ) w b c x) j =
      if b j = 0 then 1 else 0)
    (hz : ∀ i, eval (limitPoint (Sum.elim id τ) w b c x) (f i) = 0) : w = 0 := by
  have hzero : IsProjectiveZero τ f (limitPoint (Sum.elim id τ) w b c x) :=
    ⟨limit_nonzero h hx hn,hz⟩
  have hb (j) : b j = 0 := by
    by_contra he
    exact ha _ hzero j ((hn j).trans (ite_eq_right he))
  have hh (j) := (hn j).trans (ite_eq_left (hb j))
  funext i
  by_contra hi
  apply hc _ (chart_zero hh hz) i
  simp [limitPoint,hb,show w i ≠ 0 from hi]

abbrev chartDegrees (d : ι → β → ℕ) : β ⊕ ι → β → ℕ :=
  Sum.elim (fun j => Pi.single j 1) d

abbrev movedRows (τ : ι → β) (f : ι → MvPolynomial (β ⊕ ι) K) (a c : β ⊕ ι → K)
    (k : β ⊕ ι) : MvPolynomial (β ⊕ ι) K :=
  shift c (chartRows (Sum.elim id τ) f a k)

variable {P : β ⊕ ι → MixedVolume.Poly (β ⊕ ι)}

theorem moved_support (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i))
    (hP : ∀ k, (P k).body = blockPoly (Sum.elim id τ) (chartDegrees d k)) (a c : β ⊕ ι → K)
    (k : β ⊕ ι) : movedRows τ f a c k ∈ MixedVolume.slice K (P k).body := by
  have h : Minima (Sum.elim id τ) 0 0 :=
    ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ h => (h rfl).elim⟩
  rw [hP]
  cases k with
  | inl j => exact (shift_chart h a c 0 j).1
  | inr i => exact (shift_homogeneous h c 0 (hf i)).1

theorem moved_bernstein (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i))
    (hP : ∀ k, (P k).body = blockPoly (Sum.elim id τ) (chartDegrees d k))
    (ha : Covers τ f a) (hc : Avoids τ f a c) :
    BernsteinCondition P (movedRows τ f a c) := by
  intro w hw x hx
  obtain ⟨b,h⟩ := minima_exist (Sum.elim id τ) w
  apply hw
  apply no_limit ha hc h hx.1
  · intro j
    apply sub_eq_zero.mp
    exact (FaceValue.eval_initial h (hP (.inl j)) (shift_chart h a c x j)).symm.trans
      (hx.2 (.inl j))
  intro i
  exact (FaceValue.eval_initial h (hP (.inr i)) (shift_homogeneous h c x (hf i))).symm.trans
    (hx.2 (.inr i))

theorem moved_equality [IsAlgClosed K]
    (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i))
    (ha : Covers τ f a) (hc : Avoids τ f a c) :
    ∃ Z : Finset (β ⊕ ι → K), (∀ x, x ∈ Z ↔ TorusZero (movedRows τ f a c) x) ∧
      (∑ x ∈ Z, multiplicity (movedRows τ f a c) x) = multihomCoeff τ d := by
  let t := Sum.elim id τ
  choose V hv he using fun k => blockPoly_hull t (chartDegrees d k)
  let Q (k) : MixedVolume.Poly (β ⊕ ι) := ⟨V k,⟨0,hv k⟩⟩
  have hQ (k) : (Q k).body = blockPoly (Sum.elim id τ) (chartDegrees d k) := (he k).symm
  obtain ⟨Z,hz,_,hm⟩ := bernstein Q _ (moved_support hf hQ a c) (moved_bernstein hf hQ ha hc)
  simp_rw [hQ,mixedVolume_blocks,chartDegrees,chart_coefficient] at hm
  exact ⟨Z,hz,Nat.cast_injective (R := ℝ) hm⟩

end AlgebraicLifting.ProjectiveEq

import AlgebraicLifting.Projective.CommonChart

/-! # Multiprojective Bézout with isolated local lengths over arbitrary fields -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Projective

open MvPolynomial MixedVolume

open Finset

variable {ι β γ K S : Type} [Field K] [DecidableEq β]

theorem proportional_of_normalized [Fintype γ] {t : γ → β} {a b x y : γ → K}
    (ha : InChart t a x) (hb : InChart t b y)
    (h : Proportional t (normalize t a x) (normalize t b y)) :
    Proportional t x y := by
  intro i k hik
  have he := h i k hik
  simp only [normalize, rescale, hik] at he
  rw [mul_mul_mul_comm, mul_mul_mul_comm _ (x k)] at he
  exact mul_left_cancel₀ (mul_ne_zero (inv_ne_zero (ha _)) (inv_ne_zero (hb _))) he

variable [Fintype ι] [Fintype β] {τ : ι → β} {d : ι → β → ℕ}
  {f : ι → MvPolynomial (β ⊕ ι) K}

/-- One chart per representative, with no common chart assumption. Distinctness
is tested on projective points. -/
theorem projective_family [Fintype S]
    (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i))
    (x a : S → β ⊕ ι → K) (hx : ∀ s, IsIsolatedIn τ f (x s) (a s))
    (hd : ∀ s r, Proportional (Sum.elim id τ) (x s) (x r) → s = r) :
    ∑ s, projMultiplicity τ f (x s) (a s) ≤ multihomCoeff τ d := by
  classical
  let t := Sum.elim id τ
  let z s := normalize t (a s) (x s)
  have hz (s j) : chartSum t (a s) (z s) j = 1 := chart_normalize _ _ _ (hx s).1 j
  have hi (s r) (h : Proportional t (z s) (z r)) : s = r :=
    hd s r (proportional_of_normalized (hx s).1 (hx r).1 h)
  obtain ⟨F,y,hF,hy,hiso,hlen⟩ := common_chart (AlgebraicClosure K) hf z a hz
    (fun s => (hx s).2) hi
  have hb := Intersection.multihomMultiplicityBezout t (Sum.elim (fun k => Pi.single k 1) d)
    F hF (univ.image y) (by rintro _ hu; obtain ⟨s,_,rfl⟩ := mem_image.mp hu; exact hiso s)
  unfold t at hb
  rw [sum_image hy.injOn, chart_coefficient] at hb
  exact (sum_congr rfl (fun s _ => hlen s)).le.trans hb

/-- A finite collection of representatives for distinct points of the product,
each with its own choice of affine linear forms. -/
theorem projMultiplicityBezout (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i))
    (Z : Finset (β ⊕ ι → K)) (a : (β ⊕ ι → K) → β ⊕ ι → K)
    (hz : ∀ x ∈ Z, IsIsolatedIn τ f x (a x))
    (hd : ∀ x ∈ Z, ∀ y ∈ Z, Proportional (Sum.elim id τ) x y → x = y) :
    ∑ x ∈ Z, projMultiplicity τ f x (a x) ≤ multihomCoeff τ d := by
  rw [← sum_attach Z (fun x => projMultiplicity τ f x (a x))]
  exact projective_family hf (fun s : Z => s.val) (fun s => a s.val)
    (fun s => hz _ s.property) (fun s r h => Subtype.ext (hd _ s.property _ r.property h))

/-- Standard affine patches can vary independently by block and by point. -/
theorem standard_chart_bezout [Fintype S] [DecidableEq ι]
    (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i))
    (x : S → β ⊕ ι → K) (k : S → β → β ⊕ ι)
    (hk : ∀ s j, Sum.elim id τ (k s j) = j) (hn : ∀ s j, x s (k s j) ≠ 0)
    (hz : ∀ s, IsIsolatedZero
      (chartRows (Sum.elim id τ) f (standardForm (Sum.elim id τ) (k s)))
      (normalize (Sum.elim id τ) (standardForm (Sum.elim id τ) (k s)) (x s)))
    (hd : ∀ s r, Proportional (Sum.elim id τ) (x s) (x r) → s = r) :
    ∑ s, projMultiplicity τ f (x s) (standardForm (Sum.elim id τ) (k s)) ≤
      multihomCoeff τ d :=
  projective_family hf x (fun s => standardForm _ (k s))
    (fun s => ⟨(standard_open (hk s) (x s)).mpr (hn s), hz s⟩) hd

end AlgebraicLifting.Projective

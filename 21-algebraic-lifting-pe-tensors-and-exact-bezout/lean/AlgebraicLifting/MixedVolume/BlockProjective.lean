import AlgebraicLifting.MixedVolume.BlockJacobian

/-! # Projective zeros and normalized representatives

Add one homogeneous coordinate per block. Simple projective zeros are
classes of admissible representatives at which the Jacobian has full
row rank. Two representatives coincide as projective points if their
two-by-two minors in every block vanish. -/

noncomputable section
namespace AlgebraicLifting.MixedVolume
open Finset MvPolynomial
variable {γ ι β K L S : Type} [Field K] [Field L]

def Proportional (t : γ → β) (x y : γ → K) : Prop :=
  ∀ i k, t i = t k → x i * y k = x k * y i

theorem Proportional.trans {t : γ → β} {x y z : γ → K}
    (h : Proportional t x y) (g : Proportional t y z)
    (hy : ∀ j, ∃ r, t r = j ∧ y r ≠ 0) : Proportional t x z := by
  intro i k hik
  obtain ⟨r, hr, hn⟩ := hy (t i)
  apply mul_right_cancel₀ hn
  calc
    x i * z k * y r = x i * y r * z k := by ring
    _ = x r * y i * z k := by rw [h i r hr.symm]
    _ = x r * y k * z i := by rw [mul_assoc, g i k hik, mul_assoc]
    _ = x k * y r * z i := by rw [h k r (hr.trans hik).symm]
    _ = x k * z i * y r := by ring

theorem proportional_of_rescale_eq
    (t : γ → β) (e : K →+* L) (x y : γ → K) (a b : β → L)
    (ha : ∀ j, a j ≠ 0) (hb : ∀ j, b j ≠ 0)
    (h : rescale t a (e ∘ x) = rescale t b (e ∘ y)) : Proportional t x y := by
  intro i k hik
  have hi : a (t i) * e (x i) = b (t i) * e (y i) := congrFun h i
  have hk : a (t k) * e (x k) = b (t k) * e (y k) := congrFun h k
  rw [hik] at hi
  apply e.injective
  rw [map_mul, map_mul]
  apply mul_left_cancel₀ (mul_ne_zero (ha (t k)) (hb (t k)))
  calc
    _ = (a (t k) * e (x i)) * (b (t k) * e (y k)) := by ring
    _ = (a (t k) * e (x k)) * (b (t k) * e (y i)) := by rw [hi, hk, mul_comm]
    _ = _ := by ring

variable [Fintype ι] [Fintype β]

def SimpleRepresentative (τ : ι → β) (f : ι → MvPolynomial (β ⊕ ι) K) :=
  {x : β ⊕ ι → K //
    (∀ j, ∃ k, Sum.elim id τ k = j ∧ x k ≠ 0) ∧
    (∀ i, eval x (f i) = 0) ∧
    (Matrix.of fun i k => eval x (pderiv k (f i))).rank = Fintype.card ι}

def projectiveRelation (τ : ι → β) (f : ι → MvPolynomial (β ⊕ ι) K) :
    Setoid (SimpleRepresentative τ f) where
  r x y := Proportional (Sum.elim id τ) x.val y.val
  iseqv :=
    { refl x := fun i j _ => mul_comm (x.val i) (x.val j)
      symm := fun h i j he => by rw [mul_comm, ← h i j he, mul_comm]
      trans := fun {x y z} h g => Proportional.trans h g y.property.1 }

def SimpleProjectiveZeros (τ : ι → β) (f : ι → MvPolynomial (β ⊕ ι) K) :=
  Quotient (projectiveRelation τ f)

variable [DecidableEq β] [DecidableEq ι]

/-- Adjoin block normalizations after extending scalars to an infinite
field. This increases both the equation and variable count by the number
of blocks and preserves simplicity. -/
theorem projective_chart [Fintype S] [Infinite L] (e : K →+* L) (τ : ι → β)
    (d : ι → β → ℕ) (f : ι → MvPolynomial (β ⊕ ι) K)
    (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i))
    (x : S → SimpleRepresentative τ f)
    (hx : ∀ s r, Proportional (Sum.elim id τ) (x s).val (x r).val → s = r) :
    ∃ F : β ⊕ ι → MvPolynomial (β ⊕ ι) L,
      (∀ i j, blockDegree (Sum.elim id τ) j (F i) ≤
        (Sum.elim (fun k => Pi.single k 1) d i) j) ∧
      Nonempty (S ↪ Core.SimpleZeros F) := by
  let t := Sum.elim id τ
  let u (s) := e ∘ (x s).val
  have hu (s j) : ∃ i, t i = j ∧ u s i ≠ 0 := by
    obtain ⟨i, hi, hn⟩ := (x s).property.1 j
    exact ⟨i, hi, (map_ne_zero e).mpr hn⟩
  obtain ⟨a, ha⟩ := avoidHyperplanes t u hu
  let c (s : S) (j : β) := (chartSum t a (u s) j)⁻¹
  let y s := rescale t (c s) (u s)
  let g i := MvPolynomial.map e (f i)
  let F := Sum.elim (fun j => blockForm t a j - 1) g
  have hc (s j) : c s j ≠ 0 := inv_ne_zero (ha s j)
  have hy (s j) : chartSum t a (y s) j = 1 := chart_normalize t a (u s) (ha s) j
  have hg (i) : BlockHomogeneous t (d i) (g i) := (hf i).map e
  have hz (s i) : eval (y s) (g i) = 0 := by
    rw [show y s = rescale t (c s) (u s) from rfl, (hg i).eval_rescale]
    change _ * eval (e ∘ (x s).val) (MvPolynomial.map e (f i)) = _
    rw [Core.mapPoint, (x s).property.2.1, map_zero, mul_zero]
  refine ⟨F, ?_, ⟨⟨fun s => ⟨y s, ?_, ?_⟩, ?_⟩⟩⟩
  · rintro (j | i) k
    · exact chart_degree t a j k
    · exact (hg i).degree k
  · rintro (j | i)
    · change eval (y s) (blockForm t a j - 1) = 0
      rw [map_sub, eval_blockForm, hy, map_one, sub_self]
    · exact hz s i
  · exact chart_independence t d g hg a (y s) (hz s) (hy s)
      (rescaledRows e t d f hf (x s).val (x s).property.2.2 (c s) (hc s))
  · intro s r he
    exact hx s r (proportional_of_rescale_eq t e _ _ _ _ (hc s) (hc r) (congrArg Subtype.val he))

end AlgebraicLifting.MixedVolume

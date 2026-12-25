import TwistCompatibility.Elliptic.Fibers.Selection

noncomputable section
namespace TwistCompatibility.Elliptic.Phase.System
open Matrix Submodule
open TwistCompatibility.Upstream.Frequency
open scoped Classical

variable {ι ο K : Type} [Fintype ι] [Fintype ο] [Field K] (D : System ι ο K)

variable {I : Finset ι} {t q s u : ι → K}

omit [Fintype ο] in
/-- The part of a lower equation independent of its own frequency depends
only on upper frequencies. -/
theorem lower_transpose (L : Matrix ι ι K)
    (hl : ∀ i j, D.e i = 0 → D.e j = 0 → L i j = 0)
    (i : ι) (hi : D.e i = 0) (ht : ∀ j, D.e j ≠ 0 → t j = q j) :
    (Lᵀ *ᵥ t) i = (Lᵀ *ᵥ q) i := by
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : D.e j = 0
  · simp only [transpose_apply,hl j i h hi,zero_mul]
  · rw [ht j h]

theorem lower_difference (i : ι) (hi : D.e i = 0)
    (ht : ∀ j, D.e j ≠ 0 → t j = q j) (x : ι → K) (v : ο → K) :
    (D.border t *ᵥ Sum.elim x v) (.inl i) =
      (D.border q *ᵥ Sum.elim x v) (.inl i) + (t i - q i) * (D.W *ᵥ x) i := by
  have h := D.lower_transpose D.W D.lower i hi
    (t := (diagonal t *ᵥ x)) (q := (diagonal q *ᵥ x))
    (fun j hj => by simp [Matrix.mulVec_diagonal, ht j hj])
  simp only [border, fromBlocks_mulVec, Sum.elim_inl, M, Pi.add_apply, transpose_mul,
    diagonal_transpose, add_mulVec, ← mulVec_mulVec, Matrix.mulVec_diagonal]
  change t i * (D.W *ᵥ x) i + (D.Wᵀ *ᵥ (diagonal t *ᵥ x)) i +
    D.e i * t i * x i + (D.Rᵀ *ᵥ v) i =
    q i * (D.W *ᵥ x) i + (D.Wᵀ *ᵥ (diagonal q *ᵥ x)) i +
    D.e i * q i * x i + (D.Rᵀ *ᵥ v) i + _
  rw [hi,h]
  ring

theorem lower_transfer (hc : D.Covers I q) (ht : ∀ j, D.e j ≠ 0 → t j = q j)
    (hp : ∀ j ∈ I, t j = q j)
    {L : Matrix ι ι K} (hl : ∀ i j, D.e i = 0 → D.e j = 0 → L i j = 0)
    (hs : ∀ j, D.e j ≠ 0 → s j = u j)
    (x y c : ι → K) (v w : ο → K) (he : D.R *ᵥ x = D.R *ᵥ y)
    (hx : ∀ i, D.e i = 0 →
      (D.border t *ᵥ Sum.elim x v) (.inl i) + t i * c i + (Lᵀ *ᵥ s) i = 0)
    (hy : ∀ i, D.e i = 0 →
      (D.border q *ᵥ Sum.elim y w) (.inl i) + q i * c i + (Lᵀ *ᵥ u) i = 0)
    (i : ι) (hi : D.e i = 0) (hn : (D.W *ᵥ x) i + c i ≠ 0) :
    t i = q i := by
  have heq : (D.border q *ᵥ Sum.elim x v) (.inl i) =
      (D.border q *ᵥ Sum.elim y w) (.inl i) := by
    refine Covers.extend D hc _ _ ?_ (.inl i) hi
    rintro j ⟨hj, k|k,rfl⟩
    · have hlow : D.e k = 0 := hj
      have hh := hx k hlow
      rw [D.lower_difference k hlow ht, hp k k.property, sub_self, zero_mul,
        add_zero, D.lower_transpose L hl k hlow hs] at hh
      exact add_right_cancel (add_right_cancel (hh.trans (hy k hlow).symm))
    · change (D.border q *ᵥ Sum.elim x v) (.inr k) =
        (D.border q *ᵥ Sum.elim y w) (.inr k)
      simp only [border,fromBlocks_mulVec,Sum.elim_inr,zero_mulVec,add_zero]
      exact congrFun he k
  have h := hx i hi
  rw [D.lower_difference i hi ht, heq, D.lower_transpose L hl i hi hs] at h
  have h' := hy i hi
  apply sub_eq_zero.mp
  apply mul_right_cancel₀ hn
  rw [zero_mul]
  linear_combination h - h'

variable [CharP K 2]

/-- Neither the right-hand sides nor the nonzero-row gates are required to
be homogeneous. A nonzero component of either column suffices at each row. -/
theorem selected_unique (hc : D.Covers I q) (hf : D.feasible t) (hg : D.feasible q)
    (ht : ∀ j, D.e j ≠ 0 → t j = q j) (hp : ∀ j ∈ I, t j = q j) : t = q := by
  obtain ⟨s,x,y,v,w,hs,hx,hy,he⟩ := hf
  obtain ⟨u,x',y',v',w',hu,hx',hy',he'⟩ := hg
  have hsu (j : ι) (hj : D.e j ≠ 0) : s j = u j :=
    frobenius_inj K 2 ((hs j).trans ((ht j hj).trans (hu j).symm))
  funext i
  by_cases hi : D.e i = 0
  · rcases (he i hi).1 with hn|hn
    · exact D.lower_transfer hc ht hp D.lowerY hsu x x' D.c v v' (hx.trans hx'.symm)
        (fun j h => (he j h).2.1) (fun j h => (he' j h).2.1) i hi hn
    · exact D.lower_transfer hc ht hp D.lowerX hsu y y' D.d w w' (hy.trans hy'.symm)
        (fun j h => (he j h).2.2) (fun j h => (he' j h).2.2) i hi hn
  · exact ht i hi

end TwistCompatibility.Elliptic.Phase.System

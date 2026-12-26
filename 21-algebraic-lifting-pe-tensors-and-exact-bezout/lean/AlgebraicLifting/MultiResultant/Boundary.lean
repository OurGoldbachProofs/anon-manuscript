import AlgebraicLifting.MultiResultant.Incidence

/-! Move a point off the coordinate boundary while keeping a chosen corner monomial one. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResultant

open MvPolynomial Finset MixedVolume Projective ProjectiveEq

open scoped Classical

variable {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
  {τ : ι → β} {d : Option ι → β → ℕ}
variable {K : Type} [Field K]

def path (x : β ⊕ ι → K) (t : K) : β ⊕ ι → K :=
  Sum.elim (fun j => if x (.inl j) = 0 then t else x (.inl j)) (x ∘ Sum.inr)

omit [Fintype ι] [Fintype β] [DecidableEq β] in
theorem path_zero (x : β ⊕ ι → K) : path x 0 = x := by
  funext i
  cases i with
  | inl j => by_cases h : x (.inl j) = 0 <;> simp [path,h]
  | inr _ => rfl

omit [Fintype ι] [Fintype β] [DecidableEq β] in
theorem path_one (x : β ⊕ ι → K) {j} (h : x j = 1) (t : K) : path x t j = 1 := by
  cases j <;> simp [path,h]

theorem boundary_vanishes [Infinite K] {q : CoeffRing τ d} (hq : incidence τ d q = 0)
    (c : Index τ d → K) (x : β ⊕ ι → K)
    (σ : β → β ⊕ ι) (hσ : ∀ j, Sum.elim id τ (σ j) = j) (hx : ∀ j, x (σ j) = 1)
    (hz : ∀ i, key τ d i ∈ q.vars → value c i x = 0) : spec c q = 0 := by
  let y : β ⊕ ι → Polynomial K := Sum.elim
    (fun j => if x (.inl j) = 0 then Polynomial.X else Polynomial.C (x (.inl j)))
    (Polynomial.C ∘ x ∘ Sum.inr)
  let k := corner τ d σ hσ
  have path_corner (t : K) (i : Option ι) : term i (k i) (path x t) = 1 :=
    term_corner _ _ _ (fun j => path_one _ (hx j) t) _
  let c' (a : Index τ d) : Polynomial K :=
    if key τ d a.1 ∈ q.vars then solve k (Polynomial.C ∘ c) y a else Polynomial.C (c a)
  let w (t : K) := Polynomial.evalRingHom t ∘ c'
  have he (t : K) (i : Option ι) (e : Slot τ d i) : w t ⟨i,e⟩ =
      if key τ d i ∈ q.vars then solve k c (path x t) ⟨i,e⟩ else c ⟨i,e⟩ := by
    have hy : Polynomial.evalRingHom t ∘ y = path x t := by
      funext a
      cases a with
      | inl j => by_cases h : x (.inl j) = 0 <;> simp [path,y,h]
      | inr _ => simp [path,y]
    have hm : Polynomial.evalRingHom t ∘ Polynomial.C ∘ c = c := by ext; simp
    unfold w
    simp only [Function.comp_apply,c',apply_ite]
    have h := congrFun (map_solve (Polynomial.evalRingHom t) k (Polynomial.C ∘ c) y) ⟨i,e⟩
    rw [hy,hm] at h
    by_cases hi : key τ d i ∈ q.vars
    · simpa [hi] using h
    simp [hi]
  have h0 : w 0 = c := by
    funext a
    obtain ⟨i,e⟩ := a
    rw [he]
    split
    · next hi =>
      apply solve_of_zero
      · exact path_corner _ _
      rw [path_zero]
      exact hz i hi
    rfl
  have h1 (t : K) (ht : t ≠ 0) : spec (w t) q = 0 := by
    apply chart_vanishes hq _ (path x t)
    · intro j
      by_cases h : x (.inl j) = 0 <;> simp [path,ht,h]
    intro i hi
    refine Eq.trans ?_ (solve_value k c (path x t) i (path_corner _ _))
    apply sum_congr rfl
    intro e _
    rw [he, ite_eq_left hi]
  let p := spec c' q
  have hp : p * Polynomial.X = 0 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_zero]
    by_cases ht : t = 0
    · rw [ht,mul_zero]
    change Polynomial.evalRingHom t (spec c' q) * _ = _
    rw [map_spec,h1 t ht,zero_mul]
  have hp' := congrArg (Polynomial.evalRingHom 0) ((mul_eq_zero.mp hp).resolve_right
    Polynomial.X_ne_zero)
  unfold w at h0
  rw [map_zero,show p = spec c' q from rfl,map_spec,h0] at hp'
  exact hp'

theorem projective_vanishes [Infinite K] {q : CoeffRing τ d} (hq : incidence τ d q = 0)
    (c : Index τ d → K) (x : β ⊕ ι → K) (hx : Admissible τ x)
    (hz : ∀ i, key τ d i ∈ q.vars → value c i x = 0) : spec c q = 0 := by
  choose σ hσ hn using hx
  let u j := (x (σ j))⁻¹
  have hu (j : β) : rescale (Sum.elim id τ) u x (σ j) = 1 := by
    rw [rescale,hσ]
    exact inv_mul_cancel₀ (hn j)
  apply boundary_vanishes hq c _ σ hσ hu
  intro i hi
  rw [value_rescale,hz i hi,mul_zero]

end AlgebraicLifting.MultiResultant

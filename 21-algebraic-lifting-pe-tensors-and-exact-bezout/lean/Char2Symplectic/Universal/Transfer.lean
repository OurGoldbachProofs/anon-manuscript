import Char2Symplectic.Universal.PencilLift
import Char2Symplectic.Universal.MonomialBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Universal.Frequency
open MvPolynomial
variable {ι K L S β : Type} [Field K] [Field L]

/-- The parameter cannot act on any nonzero finite dimensional ground-field space. -/
theorem noFiniteOrbit [Algebra K L] {t : L}
    (ht : LinearIndependent K (fun n : ℕ => t ^ n)) (A : Set L) (ha : A.Finite)
    (hs : ∀ x ∈ A, t * x ∈ Submodule.span K A) (x : L) (hx : x ∈ A) : x = 0 := by
  let V := Submodule.span K A
  have stable (y : L) (hy : y ∈ V) : t * y ∈ V := by
    induction hy using Submodule.span_induction with
    | mem a h => exact hs a h
    | zero => simp
    | add a b _ _ h k => rw [mul_add]; exact V.add_mem h k
    | smul c a _ h => rw [mul_smul_comm]; exact V.smul_mem c h
  by_contra h
  have li := ht.map' (LinearMap.mulRight K x) (LinearMap.ker_eq_bot.mpr (mul_left_injective₀ h))
  have : Finite A := ha
  have : Finite ℕ := li.finite_of_le_span_finite _ A (by
    rintro _ ⟨n, rfl⟩
    change t ^ n * x ∈ V
    induction n with
    | zero => simpa using (show x ∈ V from Submodule.subset_span hx)
    | succ n ih => rw [pow_succ', mul_assoc]; exact stable _ ih)
  exact not_finite ℕ

theorem independentParameter (k : Type) [Field k] :
    LinearIndependent k (fun n : ℕ =>
      (algebraMap (PowerSeries k) (FractionRing (PowerSeries k)) PowerSeries.X) ^ n) := by
  have h : LinearIndependent k (fun n : ℕ => (PowerSeries.X : PowerSeries k) ^ n) := by
    rw [linearIndependent_iff']
    intro s c hc n hn
    have e := congrArg (PowerSeries.coeff n) hc
    simpa [map_sum, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow, hn] using e
  let a := IsScalarTower.toAlgHom k (PowerSeries k) (FractionRing (PowerSeries k))
  have ha : Function.Injective a := IsFractionRing.injective _ _
  simpa [Function.comp_def, a] using h.map' a.toLinearMap (LinearMap.ker_eq_bot.mpr ha)

abbrev term (e : ι →₀ ℕ) : MvPolynomial ι K := monomial e 1

/-- Finite Macaulay certificates. A window may depend on the target exponent.
Only the *sum* of the substituted multiples has to stay in the window. -/
def Windows [Fintype ι] (f g : ι → MvPolynomial ι K) (B : β → MvPolynomial ι K) : Prop :=
  ∀ e : ι →₀ ℕ, ∃ W : Set (ι →₀ ℕ), W.Finite ∧ e ∈ W ∧
    ∀ u ∈ W, ∃ h : ι → MvPolynomial ι K,
      term u - ∑ i, h i * g i ∈ Submodule.span K (Set.range B) ∧
      ↑(∑ i, h i * f i).support ⊆ W

theorem onTerms [Algebra K L] (φ : MvPolynomial ι K →ₗ[K] L)
    (p : MvPolynomial ι K) (V : Submodule K L)
    (h : ∀ e ∈ p.support, φ (term e) ∈ V) : φ p ∈ V := by
  rw [p.as_sum, map_sum]
  apply V.sum_mem
  intro e he
  simpa only [← map_smul, term, smul_monomial, smul_eq_mul, mul_one] using
    V.smul_mem (p.coeff e) (h e he)

variable [Fintype ι] [Fintype S] [Fintype β]

theorem transferBound [Algebra K L] (f g : ι → MvPolynomial ι K)
    (B : β → MvPolynomial ι K) (cert : Windows f g B)
    (t : L) (ht : LinearIndependent K (fun n : ℕ => t ^ n))
    (y : S → ι → L) (hy : Function.Injective y)
    (hz : ∀ s i, aeval (y s) (f i) + t * aeval (y s) (g i) = 0) :
    Fintype.card S ≤ Fintype.card β := by
  classical
  let E : MvPolynomial ι K →ₐ[K] (S → L) := AlgHom.pi fun s => aeval (y s)
  let U := Submodule.span L (Set.range (E ∘ B))
  have top : U = ⊤ := by
    by_contra hn
    obtain ⟨l, hl, hU⟩ := U.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hn)
    let φ := (l.restrictScalars K).comp E.toLinearMap
    have hb : Submodule.span K (Set.range B) ≤ LinearMap.ker φ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨b,rfl⟩
      exact hU (Submodule.subset_span (Set.mem_range_self (f := E ∘ B) b))
    have vanish (e : ι →₀ ℕ) : φ (term e) = 0 := by
      obtain ⟨W, hw, he, hc⟩ := cert e
      let A := (φ ∘ term) '' W
      apply noFiniteOrbit ht A (hw.image _) _ _ (Set.mem_image_of_mem _ he)
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨h, h₁, h₂⟩ := hc u hu
      have heq := LinearMap.mem_ker.mp (hb h₁)
      rw [map_sub, sub_eq_zero] at heq
      have rel : t • E (∑ i, h i * g i) = -E (∑ i, h i * f i) := by
        funext s
        change t * aeval (y s) _ = -aeval (y s) _
        rw [map_sum, map_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_mul, map_mul, eq_neg_of_add_eq_zero_left (hz s i)]
        ring
      change t * φ (term u) ∈ _
      rw [heq]
      change t • l (E _) ∈ _
      rw [← map_smul, rel, map_neg]
      apply Submodule.neg_mem
      exact onTerms φ _ _ fun d hd => Submodule.subset_span (Set.mem_image_of_mem _ (h₂ hd))
    apply hl
    apply LinearMap.ext
    intro b
    rw [LinearMap.zero_apply]
    obtain ⟨p, rfl⟩ := interpolate y hy b
    rw [p.as_sum, map_sum, map_sum]
    apply Finset.sum_eq_zero
    intro e _
    have eq : values y (monomial e (p.coeff e)) = p.coeff e • E (term e) := by
      funext s
      change eval (y s) _ = _ * aeval (y s) _
      simp [term, aeval_def, eval_monomial, eval₂_monomial]
    rw [eq, map_smul, show l (E (term e)) = 0 from vanish e, smul_zero]
  have h := finrank_span_le_card (R := L) (Set.range (E ∘ B))
  unfold U at top
  rw [top, finrank_top, Module.finrank_pi, Set.toFinset_card] at h
  exact h.trans (Fintype.card_range_le _)

variable [DecidableEq ι]

theorem windowFamilyBound (f g : ι → MvPolynomial ι K)
    (B : β → MvPolynomial ι K) (cert : Windows f g B)
    (x : S → ι → K) (hx : Function.Injective x) (hz : ∀ s i, eval (x s) (f i) = 0)
    (hj : ∀ s, (Matrix.of fun i j => eval (x s) (pderiv j (f i))).det ≠ 0) :
    Fintype.card S ≤ Fintype.card β := by
  choose y hy he using fun s => pencilLift f g (x s) (hz s) (hj s)
  let L := FractionRing (PowerSeries K)
  let a := algebraMap (PowerSeries K) L
  have ha : Function.Injective a := IsFractionRing.injective _ _
  refine transferBound f g B cert _ (independentParameter K) (fun s => a ∘ y s) ?_ ?_
  · intro s u h
    apply hx
    funext i
    rw [← hy s, ← hy u, show y s i = y u i from ha (congrFun h i)]
  · intro s i
    have h := congrArg a (he s i)
    simp only [map_zero, map_add, map_mul, aeval_def, eval₂_comp_left] at h
    simp only [aeval_def]
    exact h

#print axioms windowFamilyBound
end Char2Symplectic.Universal.Frequency

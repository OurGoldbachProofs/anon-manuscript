import AlgebraicLifting.Core.Transfer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Core
open MvPolynomial
variable {ι K S : Type} [Field K] [Fintype ι] [DecidableEq ι]

/-- A finite closed set of monomial substitutions, with cycles allowed. -/
theorem sparseFamilyBound [Fintype S] {β : Type} [Fintype β]
    (f : ι → MvPolynomial ι K) (a : ι → ι →₀ ℕ) (B : β → ι →₀ ℕ)
    (cover : ∀ e : ι →₀ ℕ, ∃ W : Set (ι →₀ ℕ), W.Finite ∧ e ∈ W ∧
      ∀ u ∈ W, u ∈ Set.range B ∨ ∃ i b, u = b + a i ∧ ∀ v ∈ (f i).support, b + v ∈ W)
    (x : S → ι → K) (hx : Function.Injective x) (hz : ∀ s i, eval (x s) (f i) = 0)
    (hj : ∀ s, (Matrix.of fun i j => eval (x s) (pderiv j (f i))).det ≠ 0) :
    Fintype.card S ≤ Fintype.card β := by
  refine windowFamilyBound f (term ∘ a) (term ∘ B) ?_ x hx hz hj
  intro e
  obtain ⟨W, hw, he, h⟩ := cover e
  refine ⟨W, hw, he, fun u hu => ?_⟩
  rcases h u hu with ⟨k,rfl⟩ | ⟨i,b,rfl,hb⟩
  · refine ⟨0, ?_, by simp⟩
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
    exact Submodule.subset_span (Set.mem_range_self (f := term ∘ B) k)
  refine ⟨fun j => if j = i then term b else 0, ?_, ?_⟩
  · simp [ite_mul, term]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  intro d hd
  obtain ⟨c,hc,v,hv,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
  have : c = b := Finset.mem_singleton.mp (support_monomial_subset hc)
  exact this.symm ▸ hb v hv

omit [DecidableEq ι] in
theorem weightFinite (w : ι → ℕ) (hw : ∀ i, 0 < w i) (N : ℕ) :
    {e : ι →₀ ℕ | Finsupp.weight w e ≤ N}.Finite := by
  let U := {e : ι →₀ ℕ | Finsupp.weight w e ≤ N}
  let j : U → ι → Fin (N+1) := fun e i =>
    ⟨e.val i, Nat.lt_succ_of_le ((Finsupp.le_weight w (hw i).ne' e.val).trans e.property)⟩
  refine Set.finite_coe_iff.mp (Finite.of_injective j ?_)
  intro e d h
  exact Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))

/-- Equality in each weight constraint is allowed, even with common leading factors. -/
theorem weightedFamilyBound [Fintype S] (f : ι → MvPolynomial ι K)
    (w d : ι → ℕ) (hw : ∀ i, 0 < w i)
    (hd : ∀ i, weightedTotalDegree w (f i) ≤ w i * d i)
    (x : S → ι → K) (hx : Function.Injective x) (hz : ∀ s i, eval (x s) (f i) = 0)
    (hj : ∀ s, (Matrix.of fun i j => eval (x s) (pderiv j (f i))).det ≠ 0) :
    Fintype.card S ≤ ∏ i, d i := by
  let B := fun u : (i : ι) → Fin (d i) => Finsupp.equivFunOnFinite.symm fun i => (u i).val
  have card : Fintype.card ((i : ι) → Fin (d i)) = ∏ i, d i := by simp [Fintype.card_pi]
  rw [← card]
  refine sparseFamilyBound f (fun i => Finsupp.single i (d i)) B ?_ x hx hz hj
  intro e
  refine ⟨_, weightFinite w hw (Finsupp.weight w e), Set.mem_ofPred.mpr le_rfl, fun u hu => ?_⟩
  by_cases h : ∀ i, u i < d i
  · exact Or.inl ⟨fun i => ⟨u i, h i⟩, Finsupp.equivFunOnFinite.symm_apply_apply u⟩
  push Not at h
  obtain ⟨i, hi⟩ := h
  let b := u - Finsupp.single i (d i)
  have he : u = b + Finsupp.single i (d i) :=
    (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)).symm
  refine Or.inr ⟨i, b, he, fun v hv => ?_⟩
  change Finsupp.weight w (b + v) ≤ Finsupp.weight w e
  apply le_trans _ (show Finsupp.weight w u ≤ Finsupp.weight w e from hu)
  rw [he, map_add, map_add, Finsupp.weight_single, smul_eq_mul, mul_comm (d i)]
  exact Nat.add_le_add_left ((le_weightedTotalDegree w hv).trans (hd i)) _

def SimpleZeros (f : ι → MvPolynomial ι K) :=
  {x : ι → K // (∀ i, eval x (f i) = 0) ∧
    (Matrix.of fun i j => eval x (pderiv j (f i))).det ≠ 0}

theorem finiteOfFamily (T : Type) (n : ℕ)
    (h : ∀ {A : Type} [Fintype A] (x : A → T), Function.Injective x → Fintype.card A ≤ n) :
    Finite T ∧ Nat.card T ≤ n := by
  have hfin : Finite T := by
    apply Finite.of_not_infinite
    intro _
    have hle := h (fun i : Fin (n+1) => Infinite.natEmbedding T i)
      ((Infinite.natEmbedding T).injective.comp Fin.val_injective)
    rw [Fintype.card_fin] at hle
    exact Nat.not_succ_le_self n hle
  let : Fintype T := Fintype.ofFinite T
  exact ⟨hfin, by rw [Nat.card_eq_fintype_card]; exact h id Function.injective_id⟩

theorem weightedFiberBound (f : ι → MvPolynomial ι K)
    (w d : ι → ℕ) (hw : ∀ i, 0 < w i)
    (hd : ∀ i, weightedTotalDegree w (f i) ≤ w i * d i) :
    Finite (SimpleZeros f) ∧ Nat.card (SimpleZeros f) ≤ ∏ i, d i := by
  refine finiteOfFamily _ _ fun x hx => ?_
  exact weightedFamilyBound f w d hw hd (fun s => (x s).val)
    (Subtype.val_injective.comp hx) (fun s => (x s).property.1) (fun s => (x s).property.2)

theorem strictWeightedBound (f : ι → MvPolynomial ι K)
    (w d : ι → ℕ) (hw : ∀ i, 0 < w i)
    (hd : ∀ i, weightedTotalDegree w (f i) < w i * d i) :
    Finite (SimpleZeros f) ∧ Nat.card (SimpleZeros f) ≤ ∏ i, d i :=
  weightedFiberBound f w d hw (fun i => (hd i).le)

/-- Affine Bézout for simple zeros. No finiteness assumption on the full zero locus. -/
theorem exactBezout (f : ι → MvPolynomial ι K) (D : ι → ℕ)
    (hd : ∀ i, (f i).totalDegree ≤ D i) :
    Finite (SimpleZeros f) ∧ Nat.card (SimpleZeros f) ≤ ∏ i, D i := by
  apply weightedFiberBound f (fun _ => 1) D (fun _ => Nat.one_pos)
  intro i
  rw [one_mul]
  apply Finset.sup_le
  intro e he
  have h : Finsupp.degree e ≤ D i := (le_totalDegree he).trans (hd i)
  rwa [Finsupp.degree_eq_weight_one] at h

theorem exactFamilyBound [Fintype S] (f : ι → MvPolynomial ι K) (D : ℕ)
    (hd : ∀ i, (f i).totalDegree ≤ D) (x : S → ι → K) (hx : Function.Injective x)
    (hz : ∀ s i, eval (x s) (f i) = 0)
    (hj : ∀ s, (Matrix.of fun i j => eval (x s) (pderiv j (f i))).det ≠ 0) :
    Fintype.card S ≤ D ^ Fintype.card ι := by
  have h := exactBezout f (fun _ => D) hd
  let _ := h.1
  let u : S → SimpleZeros f := fun s => ⟨x s, hz s, hj s⟩
  have hle := Nat.card_le_card_of_injective u (fun _ _ e => hx (congrArg Subtype.val e))
  simpa only [Nat.card_eq_fintype_card (α := S), Finset.prod_const, Finset.card_univ]
    using hle.trans h.2

theorem rowDegreeBound (f : ι → MvPolynomial ι K) (D : ι → ℕ)
    (hd : ∀ i, (f i).totalDegree ≤ D i) :
    Finite (SimpleZeros f) ∧ Nat.card (SimpleZeros f) ≤ ∏ i, (D i + 1) :=
  exactBezout f (fun i => D i + 1) (fun i => (hd i).trans (Nat.le_succ _))

end AlgebraicLifting.Core

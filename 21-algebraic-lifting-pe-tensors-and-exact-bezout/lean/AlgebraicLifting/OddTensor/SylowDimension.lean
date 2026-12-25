import AlgebraicLifting.Core.Exact
import AlgebraicLifting.OddTensor.Transitive
import AlgebraicLifting.OddTensor.SylowCancellation

/-!
Finite fibers control the transcendence degree at a generic point.
Each embedding into an algebraic closure fixing the selected coordinates
yields a distinct simple zero of the same system. A transcendental extension
would give infinitely many embeddings.
-/
noncomputable section
namespace AlgebraicLifting.OddTensor

open MvPolynomial IntermediateField
variable {A B K E : Type} [Field K] [Field E] [Algebra K E]

theorem embeddings_separated (t : A → E) (ht : adjoin K (Set.range t) = ⊤)
    (L : IntermediateField K E) :
    Function.Injective (fun φ : Field.Emb L E => fun i => φ (t i)) := by
  intro φ ψ he
  apply AlgHom.ext
  intro x
  have hx : x ∈ adjoin K (Set.range t) := by rw [ht]; exact mem_top
  induction hx using adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact congrFun he j
  | algebraMap x =>
    exact ((φ.restrictScalars K).commutes x).trans ((ψ.restrictScalars K).commutes x).symm
  | add _ _ _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul _ _ _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  | inv _ _ hx => rw [map_inv₀, map_inv₀, hx]

theorem eval_under_embedding (t : A → E) (L : IntermediateField K E)
    (φ : Field.Emb L E) (f : MvPolynomial A K) :
    eval (fun i => φ (t i)) (MvPolynomial.map (algebraMap K (AlgebraicClosure E)) f) =
      φ (aeval t f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp only [map_C, eval_C, aeval_C]; exact ((φ.restrictScalars K).commutes c).symm
  | add _ _ hf hg => simp only [map_add, hf, hg]
  | mul_X _ _ hf => simp only [map_mul, map_X, eval_X, aeval_X, hf]

variable [Fintype A] [Fintype B] {m p : ℕ}

/-- A finite set of selected parameters generates the extension up to algebraicity
if the remaining coordinates satisfy the displayed Frobenius relations. -/
theorem algebraic_of_power_equations [CharP E p] (hm : p ∣ m)
    (t : A → E) (ht : adjoin K (Set.range t) = ⊤) (w : B → E)
    (h : A → MvPolynomial A K) (g : A → B → MvPolynomial A K) (c : A → B → E)
    (hc : ∀ i j, c i j ∈ adjoin K (Set.range w))
    (hn : ∀ i, aeval t (h i) ≠ 0)
    (he : ∀ i, t i * (aeval t (h i)) ^ m + ∑ j, c i j * (aeval t (g i j)) ^ m = 0) :
    Algebra.IsAlgebraic (adjoin K (Set.range w)) E := by
  classical
  let L := adjoin K (Set.range w)
  let F := AlgebraicClosure E
  let u := MvPolynomial.map (algebraMap K F) (σ := A)
  let b : A → B → L := fun i j => ⟨c i j, hc i j⟩
  let f : A → MvPolynomial A F := fun i =>
    X i * (u (h i)) ^ m + ∑ j, C (algebraMap L F (b i j)) * (u (g i j)) ^ m
  let y : Field.Emb L E → A → F := fun φ i => φ (t i)
  have huu (φ : Field.Emb L E) (P : MvPolynomial A K) :
      eval (y φ) (u P) = φ (aeval t P) := eval_under_embedding t L φ P
  have hz (φ : Field.Emb L E) (i) : eval (y φ) (f i) = 0 := by
    have hb (j) : algebraMap L F (b i j) = φ (c i j) := (φ.commutes (b i j)).symm
    simpa only [f, map_add, map_mul, map_sum, eval_X, eval_C, hb, map_pow,
      huu, map_zero] using congrArg φ (he i)
  have hj (φ : Field.Emb L E) :
      (Matrix.of fun i j => eval (y φ) (pderiv j (f i))).det ≠ 0 := by
    have hm' := (CharP.cast_eq_zero_iff (MvPolynomial A F) p m).mpr hm
    have e : (Matrix.of fun i j => eval (y φ) (pderiv j (f i))) =
        Matrix.diagonal (fun i => φ (aeval t (h i)) ^ m) := by
      ext i j
      simp [f, hm', pderiv_X, Pi.single_apply, Matrix.diagonal_apply, apply_ite (eval (y φ)),
        huu]
    rw [e, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      pow_ne_zero _ ((map_ne_zero_iff φ φ.injective).mpr (hn i))
  let z : Field.Emb L E → Core.SimpleZeros f := fun φ => ⟨y φ, hz φ, hj φ⟩
  have := (Core.exactBezout f (fun i => (f i).totalDegree) (fun _ => le_rfl)).1
  have hfin := Finite.of_injective z
    (fun _ _ e => embeddings_separated t ht L (congrArg Subtype.val e))
  by_contra hbad
  have : Algebra.Transcendental L E := Algebra.transcendental_iff_not_isAlgebraic.mpr hbad
  exact not_finite (Field.Emb L E)

theorem trdeg_of_algebraic_adjoin (w : B → E)
    (ha : Algebra.IsAlgebraic (adjoin K (Set.range w)) E) :
    Algebra.trdeg K E ≤ Fintype.card B := by
  have := isAlgebraic_adjoin_iff_top.mp ha
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk K (Set.range w)).trans
    (Cardinal.mk_range_le.trans (Cardinal.mk_fintype B).le)


open Matrix

omit [Fintype B] in
theorem algebraicAtMinor [DecidableEq A] [CharP E p] (hm : p ∣ m) (hm' : 0 < m)
    (M : Matrix A B (MvPolynomial A K)) (t : A → E) (ht : adjoin K (Set.range t) = ⊤)
    (hl : DiagLaw (M.map (aeval t)) t m)
    (s : Finset A) (v : ↥s → B)
    (hn : ((M.map (aeval t)).transpose.submatrix v Subtype.val).det ≠ 0)
    (he : Submodule.span E (Set.range ((M.map (aeval t)).col ∘ v)) =
      Submodule.span E (Set.range (M.map (aeval t)).col)) :
    Algebra.IsAlgebraic (adjoin K (Set.range (fun i : ↥s => t i.val))) E := by
  let N := M.map (aeval t)
  let w : ↥s → E := fun j => t j.val
  let x : {i // i ∉ s} → E := fun j => t j.val
  let U := M.transpose.submatrix v (Subtype.val : ↥s → A)
  let b : A → ↥s → MvPolynomial A K := fun i j => -M i (v j)
  let h := fun i => if i ∈ s then 1 else U.det
  let g := fun i j => if i ∈ s then 1 else U.cramer (b i) j
  let c := fun i (j : ↥s) => if i ∈ s then if i = j.val then -w j else 0 else w j
  have hu : aeval t U.det = (N.transpose.submatrix v Subtype.val).det := by
    exact RingHom.map_det (aeval t).toRingHom U
  have hg (i : A) (j : ↥s) :
      aeval t (U.cramer (b i) j) =
        (N.transpose.submatrix v Subtype.val).cramer (fun k => -N i (v k)) j := by
    rw [cramer_apply, cramer_apply]
    refine (RingHom.map_det (aeval (R := K) t).toRingHom (U.updateCol j (b i))).trans (congrArg Matrix.det ?_)
    ext k l
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, updateCol_apply]
    split
    · exact map_neg (aeval (R := K) t) (M i (v k))
    · rfl
  have ht' : joinVec s w x = t := by
    funext i
    unfold joinVec
    split <;> rfl
  refine algebraic_of_power_equations hm t ht w h g c ?_ ?_ ?_
  · intro i j
    have hw : w j ∈ adjoin K (Set.range w) := subset_adjoin _ _ (Set.mem_range_self _)
    unfold c
    split
    · split
      · exact neg_mem hw
      · exact zero_mem _
    · exact hw
  · intro i
    unfold h
    split
    · simp
    · rw [hu]
      exact hn
  · intro i
    by_cases hi : i ∈ s
    · let k : ↥s := ⟨i, hi⟩
      have hh : ∀ j : ↥s, i = j.val ↔ k = j := fun j => ⟨fun e => Subtype.ext e, congrArg Subtype.val⟩
      simp [h, g, c, hi, hh, k, w]
    · have hj := nullEquation N s v he w x hm' (by rw [ht']; exact hl) ⟨i, hi⟩
      simp only [h, g, c, hi, ↓reduceIte, hu, hg]
      exact hj

/-- The Cramer chart controls geometric dimension at arbitrary generic points.
No degree bound and no perfectness of the ground field are required. -/
theorem trdeg_of_diagLaw [CharP E p] (hm : p ∣ m) (hm' : 0 < m)
    (M : Matrix A B (MvPolynomial A K)) (t : A → E) (ht : adjoin K (Set.range t) = ⊤)
    (hl : DiagLaw (M.map (aeval t)) t m) :
    Algebra.trdeg K E ≤ (M.map (aeval t)).rank := by
  classical
  let N := M.map (aeval t)
  obtain ⟨s, v, hs, hn, he⟩ := chooseMinor N
  let w : ↥s → E := fun j => t j.val
  change Algebra.trdeg K E ≤ N.rank
  rw [← hs, ← Fintype.card_coe]
  apply trdeg_of_algebraic_adjoin w
  exact algebraicAtMinor hm hm' M t ht hl s v hn he

variable {d : ℕ} {G : Subgroup (Equiv.Perm (Fin (d+1)))}

theorem trdeg_of_mixed [CharP E p] (hm : p ∣ d+1) (hG : MixedDivisible p G A)
    (T : (Fin (d+1) → A) → MvPolynomial A K)
    (hi : PositionInvariant G T) (hd : ∀ i, T (fun _ => i) = X i)
    (t : A → E) (ht : adjoin K (Set.range t) = ⊤) :
    Algebra.trdeg K E ≤ (flat (aeval t ∘ T)).rank := by
  let M : Matrix A (Fin d → A) (MvPolynomial A K) := Matrix.of fun i j => T (Fin.cons i j)
  refine trdeg_of_diagLaw hm (Nat.succ_pos d) M t ht (flattenLaw (aeval t ∘ T) t ?_)
  intro y
  have hy := sylowDiag hG (aeval t ∘ T) (fun a g => congrArg (aeval t) (hi a g)) y
  simpa only [Function.comp_apply, hd, aeval_X] using hy

/-- Rank one needs transitivity and divisibility, even if the degree is not a prime power. -/
theorem trdeg_rank_one [CharP E p] (hm : p ∣ d+1)
    (hG : MulAction.IsPretransitive G (Fin (d+1)))
    (T : (Fin (d+1) → A) → MvPolynomial A K)
    (hi : PositionInvariant G T) (hd : ∀ i, T (fun _ => i) = X i)
    (t : A → E) (ht : adjoin K (Set.range t) = ⊤)
    (hr : (flat (aeval t ∘ T)).rank ≤ 1) :
    Algebra.trdeg K E ≤ 1 := by
  classical
  by_cases hz : ∀ i, t i = 0
  · let w := fun _ : Unit => (0 : E)
    rw [show (1 : Cardinal) = ↑(Fintype.card Unit) by simp]
    refine trdeg_of_algebraic_adjoin w (algebraic_of_power_equations hm t ht w
      (fun _ => (1 : MvPolynomial A K)) (fun _ _ => 0) (fun _ _ => 0) ?_ ?_ ?_)
    · exact fun _ _ => zero_mem _
    · simp
    · simp [hz]
  push Not at hz
  obtain ⟨j, hj⟩ := hz
  let U := aeval t ∘ T
  have hu (i) : U (fun _ => i) = t i := by simp [U, hd]
  have hpos (k : Fin (d+1)) : ∃ u : Equiv.Perm (Fin (d+1)),
      u 0 = k ∧ ∀ a, U (a ∘ u) = U a := by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (0 : Fin (d+1)) k
    exact ⟨g.val, hg, fun a => congrArg (aeval t) (hi a g)⟩
  obtain ⟨v, hv⟩ := pureOfRankOne U hpos hr j (by rwa [hu])
  have he (i) : t i = t j * v i ^ (d+1) := by
    simpa only [hu, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hv (fun _ => i)
  have hvj : v j ^ (d+1) = 1 := (mul_right_inj' hj).mp ((he j).symm.trans (mul_one _).symm)
  let W (i : A) := T (Fin.cons i (fun _ => j))
  have hw (i) : aeval t (W i) = t j * (v i * v j ^ d) := by
    change U (Fin.cons i (fun _ => j)) = _
    simpa only [hu, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin] using hv (Fin.cons i (fun _ => j))
  let w := fun _ : Unit => t j
  rw [show (1 : Cardinal) = ↑(Fintype.card Unit) by simp]
  refine trdeg_of_algebraic_adjoin w (algebraic_of_power_equations hm t ht w
    (fun _ => X j) (fun i _ => W i) (fun _ _ => -t j) ?_ ?_ ?_)
  · exact fun _ _ => neg_mem (subset_adjoin _ _ (Set.mem_range_self (f := w) ()))
  · simpa using fun _ : A => hj
  · intro i
    simp only [aeval_X, Fintype.sum_unique, hw, mul_pow, ← pow_mul, mul_comm d (d+1)]
    rw [pow_mul, hvj, one_pow, mul_one, he i]
    ring

end AlgebraicLifting.OddTensor

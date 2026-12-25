import AlgebraicLifting.OddTensor.Bridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.OddTensor

open Matrix MvPolynomial
variable {A B K S : Type} [Field K] {D m p : ℕ}

theorem degreeSubst (g : A → MvPolynomial B K) (hg : ∀ i, (g i).totalDegree ≤ 1)
    (f : MvPolynomial A K) : (aeval g f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro v hv
  rw [aeval_monomial, algebraMap_eq]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  apply le_trans _ (le_totalDegree hv)
  unfold Finsupp.prod Finsupp.sum
  apply (totalDegree_finsetProd _ _).trans
  apply Finset.sum_le_sum
  intro i _
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (v i) (hg i))

theorem evalSubst (g : A → MvPolynomial B K) (x : B → K) (f : MvPolynomial A K) :
    eval x (aeval g f) = eval (eval x ∘ g) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a i ha => simp only [map_mul, ha, aeval_X, eval_X, Function.comp_apply]

def atPoint (M : Matrix A B (MvPolynomial A K)) (t : A → K) := M.map (eval t)

variable [Fintype A] [DecidableEq A] [Fintype S] [CharP K p]

theorem fixedMenu {ρ : Type} [Fintype ρ] (M : Matrix A B (MvPolynomial A K)) (hD : ∀ i j, (M i j).totalDegree ≤ D)
    (hm : p ∣ m) (hp : 0 < m) (s : Finset A) (c : ρ → ↥s → B) (w : ↥s → K)
    (t : S → A → K) (ht : Function.Injective t) (hw : ∀ a i, t a i.val = w i)
    (hl : ∀ a, DiagLaw (atPoint M (t a)) (t a) m)
    (hn : ∀ a, ∃ u, ((atPoint M (t a)).transpose.submatrix (c u) Subtype.val).det ≠ 0)
    (he : ∀ a u, Submodule.span K (Set.range ((atPoint M (t a)).col ∘ c u)) =
        Submodule.span K (Set.range (atPoint M (t a)).col) ∨
      let N := atPoint M (t a)
      let U := N.transpose.submatrix (c u) Subtype.val
      U.det = 0 ∧ ∀ j, U.cramer (fun i => -N j (c u i)) = 0) :
    Fintype.card S ≤ (1 + m * (s.card * D)) ^ (Fintype.card A - s.card) := by
  let J := {i // i ∉ s}
  let g : A → MvPolynomial J K := joinVec s (fun i => C (w i)) X
  have hg (i) : (g i).totalDegree ≤ 1 := by
    unfold g joinVec
    split <;> simp
  let x : S → J → K := fun a j => t a j.val
  have hx (a) : joinVec s w (x a) = t a := by
    funext i
    unfold joinVec
    split
    · exact (hw a _).symm
    · rfl
  have hev (a) (f : MvPolynomial A K) : eval (x a) (aeval g f) = eval (t a) f := by
    rw [evalSubst]
    have eg : eval (x a) ∘ g = t a := by
      refine Eq.trans ?_ (hx a)
      funext i
      simp only [Function.comp_apply, g, joinVec]
      split <;> simp
    rw [eg]
  let U (u : ρ) : Matrix ↥s ↥s (MvPolynomial J K) := Matrix.of fun i k => aeval g (M k.val (c u i))
  let b (u : ρ) : J → ↥s → MvPolynomial J K := fun j i => -aeval g (M j.val (c u i))
  have hU (a) (u) : (eval (x a)).mapMatrix (U u) =
      (atPoint M (t a)).transpose.submatrix (c u) Subtype.val := by
    ext i k
    exact hev a _
  have hj : Fintype.card J = Fintype.card A - s.card := by
    unfold J
    simpa only [Fintype.card_coe] using Fintype.card_subtype_compl (fun i => i ∈ s)
  rw [← hj, ← Fintype.card_coe]
  let F := fun j u => equationsP m (U u) (b u) w j
  let D' := 1 + m * (Fintype.card ↥s * D)
  rw [show D' ^ Fintype.card J = ∏ _j : J, D' by simp]
  refine AlgebraicLifting.Core.selectionBound F _ ?_ x ?_ ?_ ?_
  · intro j u
    refine equationsDegree m _ _ w (fun i k => (degreeSubst g hg _).trans (hD k.val (c u i))) ?_ j
    intro k i
    unfold b
    rw [totalDegree_neg]
    exact (degreeSubst g hg _).trans (hD k.val (c u i))
  · intro a z h
    apply ht
    exact (hx a).symm.trans ((congrArg (joinVec s w) h).trans (hx z))
  · intro a j u
    rw [show F j u = equationsP m (U u) (b u) w j from rfl,evalEquations,hU]
    have hb : eval (x a) ∘ b u j = fun i => -(atPoint M (t a)) j.val (c u i) := by
      funext i
      simp only [Function.comp_apply, b, map_neg, hev]
      rfl
    rw [hb]
    rcases he a u with he|he
    · exact nullEquation _ s (c u) he w (x a) hp (by rw [hx]; exact hl a) j
    · rw [he.1,he.2 j.val]
      simp [zero_pow hp.ne']
  · intro a
    obtain ⟨u,hu⟩ := hn a
    refine ⟨fun _ => u, ?_⟩
    unfold F
    rw [jacobian m hm,hU]
    exact pow_ne_zero _ hu

theorem fixedChart (M : Matrix A B (MvPolynomial A K)) (hD : ∀ i j, (M i j).totalDegree ≤ D)
    (hm : p ∣ m) (hp : 0 < m) (s : Finset A) (c : ↥s → B) (w : ↥s → K)
    (t : S → A → K) (ht : Function.Injective t) (hw : ∀ a i, t a i.val = w i)
    (hl : ∀ a, DiagLaw (atPoint M (t a)) (t a) m)
    (hn : ∀ a, ((atPoint M (t a)).transpose.submatrix c Subtype.val).det ≠ 0)
    (he : ∀ a, Submodule.span K (Set.range ((atPoint M (t a)).col ∘ c)) =
      Submodule.span K (Set.range (atPoint M (t a)).col)) :
    Fintype.card S ≤ (1 + m * (s.card * D)) ^ (Fintype.card A - s.card) := by
  exact fixedMenu M hD hm hp s (fun _ : Unit => c) w t ht hw hl
    (fun a => ⟨(),hn a⟩) (fun a _ => Or.inl (he a))

open scoped Classical in
theorem countBy {L : Type} [Fintype L] [DecidableEq L] (f : S → L) (b : ℕ)
    (hf : ∀ i, Fintype.card {a // f a = i} ≤ b) : Fintype.card S ≤ Fintype.card L * b := by
  have h := Fintype.sum_fiberwise f (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
  rw [← h]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hf i)

end AlgebraicLifting.OddTensor

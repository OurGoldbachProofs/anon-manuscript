import OddCharPTensors.Bridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace OddTensor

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

theorem fixedChart (M : Matrix A B (MvPolynomial A K)) (hD : ∀ i j, (M i j).totalDegree ≤ D)
    (hm : p ∣ m) (hp : 0 < m) (s : Finset A) (c : ↥s → B) (w : ↥s → K)
    (t : S → A → K) (ht : Function.Injective t) (hw : ∀ a i, t a i.val = w i)
    (hl : ∀ a, DiagLaw (atPoint M (t a)) (t a) m)
    (hn : ∀ a, ((atPoint M (t a)).transpose.submatrix c Subtype.val).det ≠ 0)
    (he : ∀ a, Submodule.span K (Set.range ((atPoint M (t a)).col ∘ c)) =
      Submodule.span K (Set.range (atPoint M (t a)).col)) :
    Fintype.card S ≤ (1 + m * (s.card * D) + 1) ^ (Fintype.card A - s.card) := by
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
  let U : Matrix ↥s ↥s (MvPolynomial J K) := Matrix.of fun i k => aeval g (M k.val (c i))
  let b : J → ↥s → MvPolynomial J K := fun j i => -aeval g (M j.val (c i))
  have hU (a) : (eval (x a)).mapMatrix U =
      (atPoint M (t a)).transpose.submatrix c Subtype.val := by
    ext i k
    exact hev a _
  have hj : Fintype.card J = Fintype.card A - s.card := by
    unfold J
    simpa only [Fintype.card_coe] using Fintype.card_subtype_compl (fun i => i ∈ s)
  rw [← hj, ← Fintype.card_coe]
  refine chartBound m hm U b w (fun i k => (degreeSubst g hg _).trans (hD k.val (c i)))
    ?_ x ?_ ?_ (fun a => by rw [hU]; exact hn a)
  · intro j i
    unfold b
    rw [totalDegree_neg]
    exact (degreeSubst g hg _).trans (hD j.val (c i))
  · intro a z h
    apply ht
    exact (hx a).symm.trans ((congrArg (joinVec s w) h).trans (hx z))
  · intro a j
    rw [evalEquations, hU]
    have hb : eval (x a) ∘ b j = fun i => -(atPoint M (t a)) j.val (c i) := by
      funext i
      simp only [Function.comp_apply, b, map_neg, hev]
      rfl
    rw [hb]
    exact nullEquation _ s c (he a) w (x a) hp (by rw [hx]; exact hl a) j

open scoped Classical in
theorem countBy {L : Type} [Fintype L] [DecidableEq L] (f : S → L) (b : ℕ)
    (hf : ∀ i, Fintype.card {a // f a = i} ≤ b) : Fintype.card S ≤ Fintype.card L * b := by
  have h := Fintype.sum_fiberwise f (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
  rw [← h]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hf i)

end OddTensor

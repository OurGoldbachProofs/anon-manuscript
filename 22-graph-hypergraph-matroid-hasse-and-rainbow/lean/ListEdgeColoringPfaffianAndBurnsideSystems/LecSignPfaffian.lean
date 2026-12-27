import ListEdgeColoringPfaffianAndBurnsideSystems.LecSignFactorization
import ListEdgeColoringPfaffianAndBurnsideSystems.LecSignBlocks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Sign


variable {V E B R : Type} {d : ℕ} {I : Flags E V d}
variable [Fintype E] [DecidableEq E]

def indicator (s : Finset E) : E →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun e => if e ∈ s then 1 else 0)

@[simp] theorem indicator_apply (s : Finset E) (e : E) :
    indicator s e = if e ∈ s then 1 else 0 :=
  congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun x => if x ∈ s then 1 else (0 : ℕ))) e

def squarefree (E : Type) [Fintype E] : E →₀ ℕ := profile E 2

omit [DecidableEq E] in
@[simp] theorem squarefree_apply (e : E) : squarefree E e = 1 := by
  rw [squarefree, profile_apply]

theorem squarefree_iff (f : Fin d → Matching I) :
    (∑ a, indicator (f a).val) = squarefree E ↔ Covers f := by
  rw [Finsupp.ext_iff, Covers]
  refine forall_congr' fun e => ?_
  rw [Finsupp.finsetSum_apply, squarefree_apply]
  simp only [indicator_apply, Finset.sum_boole, Nat.cast_id,
    Finset.card_eq_one_iff_existsUnique, Finset.mem_filter, Finset.mem_univ, true_and]

variable [CommSemiring R]

omit [Fintype E] [DecidableEq E] in
theorem prod_monomials {A : Type} (s : Finset A) (ex : A → E →₀ ℕ) (w : A → R) :
    (∏ a ∈ s, MvPolynomial.monomial (ex a) (w a)) =
      MvPolynomial.monomial (∑ a ∈ s, ex a) (∏ a ∈ s, w a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, ih,
      MvPolynomial.monomial_mul_monomial]

def matchingPolynomial (w : Matching I → R) : MvPolynomial E R :=
  ∑ m, MvPolynomial.monomial (indicator m.val) (w m)

theorem matching_power (w : Matching I → R) :
    matchingPolynomial w ^ d = ∑ f : Fin d → Matching I,
      MvPolynomial.monomial (∑ a, indicator (f a).val) (∏ a, w (f a)) := by
  rw [show matchingPolynomial w ^ d = ∏ _ : Fin d, matchingPolynomial w by simp]
  unfold matchingPolynomial
  rw [Fintype.prod_sum (κ := fun _ : Fin d => Matching I)
    (fun _ m => MvPolynomial.monomial (indicator m.val) (w m))]
  exact Finset.sum_congr rfl fun f _ => prod_monomials _ (fun a => indicator (f a).val)
    (fun a => w (f a))

theorem matching_coeff (w : Matching I → R) :
    (matchingPolynomial w ^ d).coeff (squarefree E) =
      ∑ f : Decomposition I, ∏ a, w (f.val a) := by
  rw [matching_power, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, squarefree_iff]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (p := Covers) (fun _ => by simp) (fun f => ∏ a, w (f a))

variable [Fintype V] [Fintype B] [DecidableEq V] (J : (B × Bool) ≃ V)

def signIn (R : Type) [CommRing R] : ℤˣ →* R :=
  (Int.castRingHom R).toMonoidHom.comp (Units.coeHom ℤ)

/-- The generic skew Pfaffian in matching form. Endpoints of every edge are
read as false, true, while J fixes the vertex order for the Pfaffian sign. -/
def pfaffian (R : Type) [CommRing R] (I : Flags E V d) : MvPolynomial E R :=
  matchingPolynomial (I := I) (fun m => signIn R (pfSign J m.property))

theorem pfaffian_coeff (R : Type) [CommRing R] (I : Flags E V d) :
    (pfaffian J R I ^ d).coeff (squarefree E) =
      ∑ f : Decomposition I, signIn R (∏ a, pfSign J (f.val a).property) := by
  rw [pfaffian, matching_coeff]
  simp only [map_prod]

end Lec.Sign


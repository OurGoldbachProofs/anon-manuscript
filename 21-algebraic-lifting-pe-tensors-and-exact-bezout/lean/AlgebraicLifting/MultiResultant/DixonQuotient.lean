import AlgebraicLifting.MultiResultant.DixonMono

/-! The coefficient matrix, including the sign of the two divided differences. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResultant.Dixon

open EffectiveNS.Biprojective Finset
variable {a b : ℕ} {R S : Type} [CommRing R] [CommRing S]

def left (x y : R) (i : Side a b) := x^(row i).1.val * y^(row i).2.val
def right (s t : R) (i : Side a b) := s^(col i).1.val * t^(col i).2.val

theorem rectangle (u v w : Box a b) (x y s t : R) :
    ∑ j : Side a b, ∑ i : Side a b, left x y i * (entry u v w i j : R) * right s t j =
      atom u v w x y s t := by
  let f (p : Fin a) (k : Fin (2*b)) (l : Fin (2*a)) (q : Fin b) :=
    x^p.val * y^k.val * ((if k.val = sy q u v w ∧ l.val = sx p u v w
      then flag p q u v w else 0 : ℤ) : R) * (s^l.val * t^q.val)
  have hs : ∑ j : Side a b, ∑ i : Side a b, left x y i * (entry u v w i j : R) * right s t j =
      ∑ j : Fin (2*a) × Fin b, ∑ i : Fin a × Fin (2*b), f i.1 i.2 j.1 j.2 := by
    refine Fintype.sum_equiv (Equiv.ofBijective col (col_bijective a b)) _ _ fun j => ?_
    exact Fintype.sum_equiv (Equiv.ofBijective row (row_bijective a b)) _ _ fun i => rfl
  rw [hs,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [sum_comm,atom,sum_comm (f := fun p : Fin a => _)]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : flag p q u v w = 0
  · simp [f,h]
  obtain ⟨hl,hk⟩ := flag_bounds p q u v w h
  rw [sum_eq_single_of_mem (⟨_,hl⟩ : Fin (2*a)) (mem_univ _)]
  · rw [sum_eq_single_of_mem (⟨_,hk⟩ : Fin (2*b)) (mem_univ _)]
    · simp [f]
      ring
    intro k _ hne
    simp [f,show k.val ≠ sy q u v w from fun he => hne (Fin.ext he)]
  intro l _ hne
  simp [f,show l.val ≠ sx p u v w from fun he => hne (Fin.ext he)]

def evalAt (c : Index (degs a b) → R) (x y : R) (i : Fin 3) :=
  ∑ u : Box a b, c ⟨i,u⟩ * mon u x y

def quotient (c : Index (degs a b) → R) (x y s t : R) :=
  ∑ j : Side a b, ∑ i : Side a b, left x y i * matrix c i j * right s t j

theorem quotient_sum (c : Index (degs a b) → R) (x y s t : R) :
    quotient c x y s t =
      ∑ u : Box a b, ∑ v : Box a b, ∑ w : Box a b,
        c ⟨0,u⟩ * c ⟨1,v⟩ * c ⟨2,w⟩ * atom u v w x y s t := by
  have swap {I J K : Type} [Fintype I] [Fintype J] [Fintype K] (f : I → J → K → R) :
      ∑ i, ∑ j, ∑ k, f i j k = ∑ k, ∑ i, ∑ j, f i j k := by
    simp_rw [sum_comm (s := (univ : Finset J)) (t := (univ : Finset K))]
    rw [sum_comm]
  simp only [quotient,matrix,Matrix.of_apply,mul_sum,sum_mul]
  rw [swap]
  refine sum_congr rfl fun u _ => ?_
  rw [swap]
  refine sum_congr rfl fun v _ => ?_
  rw [swap]
  refine sum_congr rfl fun w _ => ?_
  rw [← rectangle]
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem quotient_identity (c : Index (degs a b) → R) (x y s t : R) :
    (x-s)*(y-t)*quotient c x y s t =
      alternant (evalAt c x y) (evalAt c s y) (evalAt c s t) := by
  rw [quotient_sum]
  have triple (f g h : Box a b → R) :
      (∑ u, f u) * (∑ v, g v) * (∑ w, h w) = ∑ u, ∑ v, ∑ w, f u * g v * h w := by
    rw [sum_mul,sum_mul]
    refine sum_congr rfl fun _ _ => ?_
    conv_lhs => lhs; rw [mul_sum]
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => mul_sum _ _ _
  simp only [alternant,evalAt,triple,← sum_sub_distrib,← sum_add_distrib]
  simp only [mul_sum]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  rw [mul_left_comm _ _ (atom ..),atom_eq]
  ring

/-- A polynomial identity over every commutative ring. In particular the
integral universal coefficient ring and its polynomial extensions are allowed. -/
theorem dixon_quotient (c : Index (degs a b) → R) (x y s t : R) :
    (x-s)*(y-t)*quotient c x y s t =
      (Matrix.of ![evalAt c x y,evalAt c s y,evalAt c s t]).det := by
  rw [quotient_identity,Matrix.det_fin_three]
  let A := evalAt c x y
  let B := evalAt c s y
  let C := evalAt c s t
  change alternant A B C = A 0 * B 1 * C 2 - A 0 * B 2 * C 1 - A 1 * B 0 * C 2 +
    A 1 * B 2 * C 0 + A 2 * B 0 * C 1 - A 2 * B 1 * C 0
  unfold alternant
  ring

end AlgebraicLifting.MultiResultant.Dixon

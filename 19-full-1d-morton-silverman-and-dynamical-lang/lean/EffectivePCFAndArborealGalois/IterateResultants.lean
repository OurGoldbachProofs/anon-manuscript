import Mathlib
import EffectivePCFAndArborealGalois.SquareClassCriterion
import EffectivePCFAndArborealGalois.RamificationWalls

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectivePCFAndArborealGalois.IterateResultants

export EffectivePCFAndArborealGalois.PreimageAction (Ω quad child root_square parent)
export EffectivePCFAndArborealGalois.SquareClassCriterion (pair_norm)
export Polynomial (C X eval derivative)

variable (m k : ℚ) (a : Ω)

noncomputable def kernelPoly : Polynomial Ω := (X-C (m : Ω))^2 + C (k:Ω)

noncomputable def fiber : ℕ → Polynomial Ω
  | 0 => X-C a
  | n+1 => (fiber n).comp (kernelPoly m k)

noncomputable def points : ℕ → Multiset Ω
  | 0 => {a}
  | n+1 => (points n).bind fun x => {child m k x 1, child m k x (-1)}

theorem evaluate (n : ℕ) (z : Ω) :
    eval z (fiber m k a n) = (quad (m:Ω) k)^[n] z - a := by
  induction n generalizing z with
  | zero => simp [fiber]
  | succ n ih =>
    rw [fiber, Polynomial.eval_comp, ih, Function.iterate_succ_apply]
    simp [kernelPoly, quad]

theorem product_pair (n : ℕ) (h : Ω → Ω) :
    ((points m k a (n+1)).map h).prod =
      ((points m k a n).map fun x => h (child m k x 1) * h (child m k x (-1))).prod := by
  rw [points]
  induction points m k a n using Multiset.induction_on with
  | empty => simp
  | cons x s ih => simp; ring

theorem product_identity (n : ℕ) (z : Ω) :
    ((points m k a n).map fun x => z - x).prod = eval z (fiber m k a n) := by
  induction n generalizing z with
  | zero => simp [fiber, points]
  | succ n ih =>
    rw [product_pair, fiber, Polynomial.eval_comp, ← ih]
    simp only [pair_norm, kernelPoly, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, quad]

theorem factorization (n : ℕ) :
    fiber m k a n = ((points m k a n).map fun x => X - C x).prod := by
  apply Polynomial.funext
  intro z
  rw [Polynomial.eval_multiset_prod, Multiset.map_map, ← product_identity]
  simp

theorem roots (n : ℕ) : (fiber m k a n).roots = points m k a n := by
  rw [factorization, Polynomial.roots_multiset_prod_X_sub_C]

theorem monic (n : ℕ) : (fiber m k a n).Monic := by
  rw [factorization]
  exact Polynomial.monic_multiset_prod_of_monic _ _ fun x _ => Polynomial.monic_X_sub_C x

theorem count (n : ℕ) : (points m k a n).card = 2^n := by
  induction n with
  | zero => simp [points]
  | succ n ih =>
    rw [points, pow_succ, ← ih]
    clear ih
    induction points m k a n using Multiset.induction_on with
    | empty => simp
    | cons x s h => simp; omega

theorem degree (n : ℕ) : (fiber m k a n).natDegree = 2^n := by
  rw [(IsAlgClosed.splits _).natDegree_eq_card_roots, roots, count]

noncomputable def normD (n : ℕ) :=
  ((points m k a n).map (derivative (fiber m k a n)).eval).prod

theorem sign_formula (n : ℕ) :
    normD m k a n = (-1:Ω)^(2^n * (2^n-1:ℕ) / 2) * (fiber m k a n).discr := by
  have h := Polynomial.resultant_deriv (f := fiber m k a n)
    (Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [degree]; positivity))
  rw [Polynomial.resultant_eq_prod_eval _ _ _ (Polynomial.natDegree_derivative_le _)
    (IsAlgClosed.splits _), (monic m k a n).leadingCoeff, one_pow, one_mul,
    mul_one, roots, degree] at h
  exact h

theorem derivative_pair (n : ℕ) (x : Ω) :
    eval (child m k x 1) (derivative (fiber m k a (n+1))) *
    eval (child m k x (-1)) (derivative (fiber m k a (n+1))) =
    4 * ((k:Ω) - x) * (eval x (derivative (fiber m k a n)))^2 := by
  have hp (i : ℤˣ) : eval (child m k x i) (kernelPoly m k) = x := by
    simpa [kernelPoly, quad] using parent m k x i
  rw [fiber, Polynomial.derivative_comp, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_comp, Polynomial.eval_comp, hp, hp]
  simp [kernelPoly, Polynomial.derivative_pow, child, PreimageAction.scalar]
  linear_combination -4 * (eval x (derivative (fiber m k a n)))^2 * root_square k x

theorem norm_step (n : ℕ) :
    normD m k a (n+1) = 2^(2^(n+1)) * ((quad (m:Ω) k)^[n] k - a) * normD m k a n ^ 2 := by
  unfold normD
  rw [product_pair]
  simp only [derivative_pair]
  rw [Multiset.prod_map_mul, Multiset.prod_map_pow, Multiset.prod_map_mul,
    Multiset.map_const', Multiset.prod_replicate, count, product_identity, evaluate]
  rw [show 2^(n+1) = 2*2^n by rw [pow_succ'], pow_mul]
  norm_num

theorem sign_value (n : ℕ) :
    (-1:Ω)^(2^(n+1) * (2^(n+1)-1:ℕ) / 2) = if n = 0 then -1 else 1 := by
  cases n with
  | zero => norm_num
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero n)]
    have he : 2^(n+1+1) * (2^(n+1+1)-1:ℕ) / 2 =
        2 * (2^n * (2^(n+1+1)-1)) := by
      generalize 2^(n+1+1)-1 = j
      rw [pow_succ, pow_succ, show 2^n*2*2*j = (2*(2^n*j))*2 by ring, Nat.mul_div_cancel _ (by decide)]
    rw [he, pow_mul]
    norm_num

theorem discriminant (n : ℕ) :
    (fiber m k a (n+1)).discr =
      (if n = 0 then -1 else 1) * 2^(2^(n+1)) *
      ((quad (m:Ω) k)^[n+1] m - a) * (fiber m k a n).discr^2 := by
  have hs := norm_step m k a n
  rw [sign_formula, sign_value, sign_formula, mul_pow, ← pow_mul, mul_comm _ 2,
    pow_mul, neg_sq, one_pow] at hs
  simp only [one_pow, one_mul] at hs
  rw [Function.iterate_succ_apply _ n, show quad (m:Ω) k m = k by simp [quad]]
  split_ifs at hs ⊢
  · linear_combination -hs
  · linear_combination hs

theorem affine_iterate (b c x : ℚ) (n : ℕ) :
    (quad ((-b/2:ℚ):Ω) ((c-b^2/4:ℚ):Ω))^[n] x =
      (((fun t : ℚ => t^2+b*t+c)^[n] x : ℚ):Ω) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    unfold quad
    push_cast
    ring

theorem standard_form (b c : ℚ) (n : ℕ) :
    (fiber (-b/2) (c-b^2/4) 0 n).discr = (RamificationWalls.towerDisc b c n : Ω) := by
  induction n with
  | zero =>
    rw [Polynomial.discr_of_degree_eq_one, RamificationWalls.towerDisc]
    · simp
    · simp [fiber]
  | succ n ih =>
    rw [discriminant, ih, affine_iterate, RamificationWalls.towerDisc]
    split <;> push_cast <;> ring

theorem singular (n : ℕ) : (fiber 0 (-1) 0 (n+2)).discr = 0 := by
  simpa [RamificationWalls.multiple_roots] using standard_form 0 (-1) (n+2)

end EffectivePCFAndArborealGalois.IterateResultants

#print axioms EffectivePCFAndArborealGalois.IterateResultants.evaluate
#print axioms EffectivePCFAndArborealGalois.IterateResultants.product_pair
#print axioms EffectivePCFAndArborealGalois.IterateResultants.product_identity
#print axioms EffectivePCFAndArborealGalois.IterateResultants.factorization
#print axioms EffectivePCFAndArborealGalois.IterateResultants.roots
#print axioms EffectivePCFAndArborealGalois.IterateResultants.monic
#print axioms EffectivePCFAndArborealGalois.IterateResultants.count
#print axioms EffectivePCFAndArborealGalois.IterateResultants.degree
#print axioms EffectivePCFAndArborealGalois.IterateResultants.sign_formula
#print axioms EffectivePCFAndArborealGalois.IterateResultants.derivative_pair
#print axioms EffectivePCFAndArborealGalois.IterateResultants.norm_step
#print axioms EffectivePCFAndArborealGalois.IterateResultants.sign_value
#print axioms EffectivePCFAndArborealGalois.IterateResultants.discriminant
#print axioms EffectivePCFAndArborealGalois.IterateResultants.affine_iterate
#print axioms EffectivePCFAndArborealGalois.IterateResultants.standard_form
#print axioms EffectivePCFAndArborealGalois.IterateResultants.singular

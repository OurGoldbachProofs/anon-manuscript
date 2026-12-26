import AlgebraicLifting.MultiResultant.DixonGrid

/-! Integral divided differences for the contribution of one monomial per equation. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResultant.Dixon

open EffectiveNS.Biprojective Finset
variable {a b : ℕ} {R S : Type} [CommRing R] [CommRing S]

def tail (i : ℕ) (x s : R) (p : ℕ) := (bit p i : R) * x^p * s^(i-1-p)

theorem tail_sum (i : Fin (a+1)) (x s : R) :
    (∑ p : Fin a, tail i x s p) * (x-s) = x^i.val - s^i.val := by
  rw [← Finset.sum_range (f := tail i x s)]
  have h : ∑ p ∈ range a, tail i x s p = ∑ p ∈ range i.val, tail i x s p := by
    symm
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    simp [tail,bit,show ¬ j < i.val from fun h => hj (mem_range.mpr h)]
  rw [h,← geom_sum₂_mul]
  congr 1
  exact sum_congr rfl fun p hp => by simp [tail,bit,mem_range.mp hp]

def component (u v w : Box a b) (x y s t : R) :=
  ∑ p : Fin a, ∑ q : Fin b, (bit p u.1 : R) * (bit q v.2 : R) *
    (x^p.val * y^(sy q u v w) * s^(sx p u v w) * t^q.val)

theorem component_eq (u v w : Box a b) (x y s t : R) :
    (x-s)*(y-t)*component u v w x y s t =
    (x^u.1.val - s^u.1.val) * (y^v.2.val - t^v.2.val) *
      (s^v.1.val * s^w.1.val * y^u.2.val * y^w.2.val) := by
  let k := s^v.1.val * s^w.1.val * y^u.2.val * y^w.2.val
  have e : component u v w x y s t =
      (∑ p : Fin a, tail u.1 x s p) * (∑ q : Fin b, tail v.2 t y q) * k := by
    unfold component
    rw [sum_mul,sum_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum,sum_mul]
    refine sum_congr rfl fun q _ => ?_
    by_cases hu : p.val < u.1.val
    · by_cases hv : q.val < v.2.val
      · rw [show sx p u v w = u.1.val-1-p.val + v.1.val + w.1.val by unfold sx; omega,
          show sy q u v w = v.2.val-1-q.val + u.2.val + w.2.val by unfold sy; omega]
        simp only [pow_add,tail,k]
        ring
      simp [tail,bit,hv]
    simp [tail,bit,hu]
  rw [e,← tail_sum u.1 x s,show y^v.2.val - t^v.2.val =
    -((∑ q : Fin b, tail v.2 t y q) * (t-y)) by rw [tail_sum,neg_sub]]
  unfold k
  ring

def atom (u v w : Box a b) (x y s t : R) :=
  ∑ p : Fin a, ∑ q : Fin b, (flag p q u v w : R) *
    (x^p.val * y^(sy q u v w) * s^(sx p u v w) * t^q.val)

theorem atom_split (u v w : Box a b) (x y s t : R) :
    atom u v w x y s t =
      component v w u x y s t - component w v u x y s t -
      component u w v x y s t + component u v w x y s t +
      component w u v x y s t - component v u w x y s t := by
  simp only [atom,component,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  simp only [flag,Int.cast_add,Int.cast_sub,Int.cast_mul,sx,sy,add_comm,add_left_comm]
  ring

def mon (u : Box a b) (x y : R) := x^u.1.val * y^u.2.val

def alternant (A B C : Fin 3 → R) : R :=
  A 0 * B 1 * C 2 - A 0 * C 1 * B 2 - B 0 * A 1 * C 2 +
  B 0 * C 1 * A 2 + C 0 * A 1 * B 2 - C 0 * B 1 * A 2

theorem atom_eq (u v w : Box a b) (x y s t : R) :
    (x-s)*(y-t)*atom u v w x y s t =
      mon u x y * mon v s y * mon w s t - mon u x y * mon v s t * mon w s y -
      mon u s y * mon v x y * mon w s t + mon u s y * mon v s t * mon w x y +
      mon u s t * mon v x y * mon w s y - mon u s t * mon v s y * mon w x y := by
  rw [atom_split]
  simp only [mul_add ((x-s)*(y-t)),mul_sub ((x-s)*(y-t)),component_eq,mon]
  ring

end AlgebraicLifting.MultiResultant.Dixon

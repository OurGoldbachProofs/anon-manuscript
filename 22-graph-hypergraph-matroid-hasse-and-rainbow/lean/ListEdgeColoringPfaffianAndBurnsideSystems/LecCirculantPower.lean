import ListEdgeColoringPfaffianAndBurnsideSystems.LecCirculantLeading

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Circulant.Power


variable {n p k : ℕ} [NeZero n] [Fact p.Prime] {R : Type} [CommRing R] [CharP R p]

theorem binomial_action (hn : n = p ^ k) (w : ZMod n → R) (i j : Fin (n-1)) :
    ((minor w).submatrix (nz n) (nz n) * pascal R (n-1) 1) i j =
      ∑ a, w a * ↑((i.val + (a.val+1)).choose (j.val+1)) := by
  rw [Matrix.mul_apply]
  let x := (nz n i).val
  let f := fun y : ZMod n => w (y-x) * ↑(y.val.choose (j.val+1))
  trans ∑ k : Fin (n-1), f (nz n k).val
  · simp only [minor,Matrix.submatrix_apply,pascal,Matrix.of_apply,f,x,nz_val]
  rw [sum_nz f (by simp [f]), ← Equiv.sum_comp (Equiv.addLeft x) f]
  refine Finset.sum_congr rfl fun a _ => ?_
  change w ((x+a)-x) * ↑((x+a).val.choose (j.val+1)) = _
  have ha := ZMod.val_lt a
  have hx : x.val = i.val + 1 := nz_val i
  rw [add_sub_cancel_left,ZMod.val_add,hx,cyclic_period R hn (by omega) (by omega),
    show i.val+1+a.val = i.val+(a.val+1) by omega]

/-- The cyclic cofactor formula survives at all prime powers. The two
binomial evaluation matrices have determinant one, so no factorial needs to
be inverted. The indexing group is cyclic. -/
theorem cofactor_prime_power (hn : n = p ^ k) (w : ZMod n → R) (hw : ∑ a, w a = 0) :
    (minor w).det = (∑ a : ZMod n, (a.val : R) * w a) ^ (n-1) := by
  have he : (minor w).submatrix (nz n) (nz n) * pascal R (n-1) 1 =
      pascal R (n-1) 0 * upper w := by
    ext i j
    rw [binomial_action hn, upper_action w hw]
  have h := congrArg Matrix.det he
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_submatrix_equiv_self,
    pascal_det,pascal_det,upper_det w hw,one_mul,mul_one] at h
  exact h

end Lec.Circulant.Power


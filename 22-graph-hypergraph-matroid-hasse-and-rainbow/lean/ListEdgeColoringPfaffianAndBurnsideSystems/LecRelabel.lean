import ListEdgeColoringPfaffianAndBurnsideSystems.LecLayers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

namespace Layers
variable {p : ℕ}

/-- Vertex relabelling and an independent permutation of the real colors. -/
def relabel (u v : Equiv.Perm (V p)) (hv : v (.inr 0) = .inr 0) (c : Board p) : Board p :=
  ⟨fun i => (u.symm.trans (row c (u.symm i))).trans v, by
    constructor
    · intro i
      change v (row c (u.symm i) (u.symm i)) = _
      rw [diag, hv]
    intro i j
    exact congrArg v (flip c _ _)⟩

theorem relabel_apply (u v : Equiv.Perm (V p)) (hv : v (.inr 0) = .inr 0)
    (c : Board p) (i j : V p) : row (relabel u v hv c) (u i) (u j) = v (row c i j) := by
  change v (row c (u.symm (u i)) (u.symm (u j))) = _
  simp

theorem relabel_fixed (u v : Equiv.Perm (V p)) (hv : v (.inr 0) = .inr 0)
    (c : Board p) :
    relabel u v hv c = c ↔ ∀ i j, row c (u i) (u j) = v (row c i j) := by
  constructor
  · intro h i j
    exact (congrArg (fun x => row x (u i) (u j)) h).symm.trans (relabel_apply u v hv c i j)
  intro h
  apply ext
  intro i j
  obtain ⟨i, rfl⟩ := u.surjective i
  obtain ⟨j, rfl⟩ := u.surjective j
  rw [relabel_apply, h]

theorem relabel_cancel (u v : Equiv.Perm (V p)) (hv : v (.inr 0) = .inr 0)
    (hi : v.symm (.inr 0) = .inr 0) (c : Board p) :
    relabel u.symm v.symm hi (relabel u v hv c) = c := by
  apply ext
  intro i j
  change v.symm (row (relabel u v hv c) (u i) (u j)) = _
  rw [relabel_apply, Equiv.symm_apply_apply]

def renameEquiv (u v : Equiv.Perm (V p)) (hv : v (.inr 0) = .inr 0) : Board p ≃ Board p :=
  let hi : v.symm (.inr 0) = .inr 0 := v.symm_apply_eq.mpr hv.symm
  ⟨relabel u v hv, relabel u.symm v.symm hi, relabel_cancel u v hv hi,
    relabel_cancel u.symm v.symm hi hv⟩

theorem weight_relabel [NeZero p] (u v : Equiv.Perm (V p)) (hv : v (.inr 0) = .inr 0)
    (c : Board p) : weight (relabel u v hv c) = weight c := by
  have eq (i : V p) : Equiv.Perm.sign (row (relabel u v hv c) (u i)) =
      Equiv.Perm.sign v * Equiv.Perm.sign u * Equiv.Perm.sign (row c i) := by
    change Equiv.Perm.sign ((u.symm.trans (row c (u.symm (u i)))).trans v) = _
    rw [Equiv.symm_apply_apply, Equiv.Perm.sign_trans, Equiv.Perm.sign_trans,
      show u.symm = u⁻¹ from rfl, Equiv.Perm.sign_inv, mul_comm _ (Equiv.Perm.sign u),
      mul_assoc]
  unfold weight
  rw [← Equiv.prod_comp u (fun i => (Equiv.Perm.sign (row (relabel u v hv c) i) : ℤ))]
  have sq (a : ℤˣ) : (a : ℤ) ^ 2 = 1 := by
    rw [pow_two, ← Units.val_mul, Int.units_mul_self, Units.val_one]
  simp only [eq, Units.val_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    V, Fintype.card_sum, ZMod.card, ← two_mul, pow_mul, sq, one_pow, one_mul]

end Layers

end Lec

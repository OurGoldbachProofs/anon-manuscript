import ListEdgeColoringPfaffianAndBurnsideSystems.LecGamma

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

namespace Layers
variable {p : ℕ} [Fact p.Prime] {a b t : F p}

def scale (ha : a ≠ 0) (hb : b ≠ 0) :=
  Equiv.Perm.sumCongr (Equiv.mulLeft₀ a ha) (Equiv.mulLeft₀ b hb)

theorem scale_shift (ha : a ≠ 0) (hb : b ≠ 0) (x y : F p) (i : V p) :
    shift (a * x) (b * y) (scale ha hb i) = scale ha hb (shift x y i) := by
  rcases i with i | i
  · exact congrArg Sum.inl (mul_add a x i).symm
  exact congrArg Sum.inr (mul_add b y i).symm

theorem scale_zero (ht : t ≠ 0) :
    scale ht (one_ne_zero (α := F p)) (.inr 0) = .inr 0 :=
  congrArg Sum.inr (one_mul _)

theorem stable_rescale (ha : a ≠ 0) (hb : b ≠ 0) (ht : t ≠ 0) (c : Board p) :
    Stable a b t (relabel (scale ha hb) (scale ht one_ne_zero) (scale_zero ht) c) ↔
      Stable 1 1 1 c := by
  let u := scale ha hb
  let v := scale ht (one_ne_zero (α := F p))
  have h1 (i : V p) : shift a b (u i) = u (shift 1 1 i) := by
    simpa only [mul_one] using scale_shift ha hb 1 1 i
  have h2 (i : V p) : shift t 0 (v i) = v (shift 1 0 i) := by
    simpa only [mul_one, mul_zero] using scale_shift ht one_ne_zero 1 0 i
  change Stable a b t (relabel u v _ c) ↔ _
  constructor
  · intro h i j
    have he := h (u i) (u j)
    rw [h1, h1, relabel_apply, relabel_apply, h2] at he
    exact v.injective he
  intro h i j
  obtain ⟨i, rfl⟩ := u.surjective i
  obtain ⟨j, rfl⟩ := u.surjective j
  rw [h1, h1, relabel_apply, relabel_apply, h2, h]

theorem common_trace (ha : a ≠ 0) (hb : b ≠ 0) (ht : t ≠ 0) :
    fixedSum a b t = fixedSum (1 : F p) 1 1 := by
  classical
  symm
  unfold fixedSum
  refine Fintype.sum_equiv (renameEquiv (scale ha hb) (scale ht one_ne_zero)
    (scale_zero ht)) _ _ fun c => ?_
  simp only [renameEquiv, Equiv.coe_fn_mk, stable_rescale, weight_relabel]

end Layers

end Lec

import ListEdgeColoringPfaffianAndBurnsideSystems.LecWideFactor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Wide

variable {m r p : ℕ}

variable (d : Anti.I m ≃ Fin (2 * m)) (σ : Equiv.Perm (Anti.I m))

theorem same_sign (hp : 2 * m < p) (ho : Odd p) :
    orientProduct p d σ = Anti.orientProduct p d σ := by
  rw [orientProduct, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro a _
  rw [Fintype.prod_bool]
  simp only [Anti.orientation, Bool.false_eq_true, ↓reduceIte, one_pow, mul_one]
  obtain ⟨n, hn⟩ := ho
  have he : p - 1 - Anti.power d σ (a, true) =
      2 * (n - m) + (2 * m - Anti.power d σ (a, true)) := by
    unfold Anti.power
    have := (d (σ (a,true))).isLt
    omega
  rw [he, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

theorem collect (hp : p = 2 * m + r + 1) (h : Anti.hit d σ) :
    factors r p d σ = ∏ a, B m r p a ^ (p + r) := by
  rw [factors, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro a _
  rw [Fintype.prod_bool, ← pow_add]
  congr 1
  unfold Anti.power
  have := h a
  have hl := (d (σ (a,false))).isLt
  have hr := (d (σ (a,true))).isLt
  omega

end Lec.Wide

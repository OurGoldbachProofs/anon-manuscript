module
public import QuarticDelPezzoAndKummerBrauerManin.QdpSigned

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

def Masks (c : Bit) := {a : Word // ∑ i, a i = c}

def maskEquiv (c : Bit) : Masks c ≃ (Fin 4 → Bit) where
  toFun x := fun i => x.val i.succ
  invFun x := ⟨Fin.cons (c - ∑ i, x i) x, by simp [Fin.sum_univ_succ]⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h := x.property
      rw [Fin.sum_univ_succ] at h
      simpa only [Fin.cons_zero] using (sub_eq_iff_eq_add.mpr h.symm)
    · simp
  right_inv x := by funext i; simp

instance maskFintype (c : Bit) : Fintype (Masks c) :=
  Fintype.ofEquiv _ (maskEquiv c).symm

theorem mask_count (c : Bit) : Fintype.card (Masks c) = 16 := by
  rw [Fintype.card_congr (maskEquiv c),Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rfl

theorem mask_parity (a : Word) (c : Bit) : (∑ i, a i) = c ↔
    (∑ i, ((a i).val : ℤ)) % 2 = (c.val : ℤ) % 2 := by
  rw [← parity_eq_aux]
  simp
where
  parity_eq_aux (x y : ℤ) : (x : Bit) = y ↔ x % 2 = y % 2 := by
    rw [ZMod.intCast_eq_intCast_iff]; rfl

end Qdp

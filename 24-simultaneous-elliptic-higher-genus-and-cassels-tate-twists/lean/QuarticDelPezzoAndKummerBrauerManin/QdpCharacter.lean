module
public import QuarticDelPezzoAndKummerBrauerManin.QdpSigned

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

variable {V : Type} [AddCommGroup V] [Fintype V]

def bitSign (b : Bit) : ℤ := if b = 0 then 1 else -1

theorem sign_add : ∀ a b : Bit, bitSign (a+b) = bitSign a * bitSign b := by decide

theorem vanishing (l : V →+ Bit) (h : ∃ x, l x ≠ 0) : ∑ x, bitSign (l x) = 0 := by
  obtain ⟨x,hx⟩ := h
  have e : (∑ y, bitSign (l (x+y))) = ∑ y, bitSign (l y) :=
    Equiv.sum_comp (Equiv.addLeft x) (fun y => bitSign (l y))
  simp only [map_add, sign_add, ← Finset.mul_sum] at e
  rw [show bitSign (l x) = -1 by simp [bitSign,hx]] at e
  omega

noncomputable def charMass (l : V →+ Bit) : ℤ := by
  classical
  exact if l = 0 then (Fintype.card V : ℤ) else 0

theorem orthogonal_sum (l : V →+ Bit) :
    ∑ x, bitSign (l x) = charMass l := by
  classical
  unfold charMass
  split
  next h => simp [h,bitSign]
  next h =>
    apply vanishing
    by_contra! hn
    exact h (AddMonoidHom.ext hn)

theorem sum_difference (f : V → ℤ) :
    (∑ x, f x)^2 = ∑ h, ∑ x, f (h+x) * f x := by
  rw [Finset.sum_comm, sq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by
    rw [← Finset.sum_mul, show ∑ h, f (h+x) = ∑ h, f h from
      Equiv.sum_comp (Equiv.addRight x) f]

end Qdp

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Descent

def Primitive (x y z : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ ((p:ℤ) ∣ x ∧ (p:ℤ) ∣ y ∧ (p:ℤ) ∣ z)

theorem normalize (P : ℤ → ℤ → ℤ → Prop)
    (down : ∀ d : ℤ, d ≠ 0 → ∀ x y z, P (d*x) (d*y) (d*z) → P x y z)
    (h : ∃ x y z, P x y z ∧ ¬ (x=0 ∧ y=0 ∧ z=0)) :
    ∃ x y z, P x y z ∧ Primitive x y z := by
  classical
  let H (n : ℕ) := ∃ x y z, P x y z ∧ ¬ (x=0 ∧ y=0 ∧ z=0) ∧
    x.natAbs + y.natAbs + z.natAbs = n
  have ex : ∃ n, H n := by
    obtain ⟨x,y,z,t,n⟩ := h
    exact ⟨_,x,y,z,t,n,rfl⟩
  obtain ⟨x,y,z,e,n,k⟩ := Nat.find_spec ex
  refine ⟨x,y,z,e,?_⟩
  rintro p hp ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩
  have nn : ¬ (a=0 ∧ b=0 ∧ c=0) := by
    rintro ⟨rfl,rfl,rfl⟩
    simp at n
  have hlt := Nat.find_min' ex (m := a.natAbs+b.natAbs+c.natAbs)
    ⟨a,b,c,down p (by exact_mod_cast hp.ne_zero) a b c e,nn,rfl⟩
  simp only [Int.natAbs_mul,Int.natAbs_natCast,← Nat.mul_add] at k
  have lt := Nat.mul_lt_mul_of_pos_right hp.one_lt
    (show 0 < a.natAbs+b.natAbs+c.natAbs by omega)
  omega

theorem clearThree (x y z : ℚ) : ∃ (d : ℚ) (a b c : ℤ),
    d ≠ 0 ∧ d*x=a ∧ d*y=b ∧ d*z=c := by
  refine ⟨x.den*(y.den:ℚ)*z.den,x.num*y.den*z.den,y.num*x.den*z.den,z.num*x.den*y.den,
    by positivity,?_,?_,?_⟩
  all_goals push_cast; rw [← Rat.den_mul_eq_num]; ring

theorem square_scale {x d : ℤ} (h : d ≠ 0) (e : IsSquare (d^2*x)) : IsSquare x := by
  obtain ⟨y,hy⟩ := e
  apply Rat.isSquare_intCast_iff.mp
  refine ⟨(y:ℚ)/d,?_⟩
  have he : (d:ℚ)^2*x=y*y := by exact_mod_cast hy
  field_simp
  linear_combination he

end Descent

end OddOrderTranscendentalBrauerAndEnriquesTowers

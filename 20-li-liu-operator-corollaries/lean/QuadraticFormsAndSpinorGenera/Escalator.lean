import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace QuadraticFormsAndSpinorGenera
namespace Escalator

/-- The half-integral Gram entries at (1,3) and (2,3) are -1/2. -/
def Q (x y z a b : ℤ) : ℤ :=
  x^2 + 2*y^2 + 4*z^2 - x*z - y*z + 29*a^2 + 145*b^2

def Represents (n : ℕ) : Prop := ∃ x y z a b : ℤ, Q x y z a b = n

theorem completed (x y z a b : ℤ) :
    8 * Q x y z a b =
    2 * (2*x-z)^2 + (4*y-z)^2 + 29*z^2 + 232*(a^2+5*b^2) := by
  unfold Q
  ring

theorem positive (x y z a b : ℤ) (h : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ a ≠ 0 ∨ b ≠ 0) :
    0 < Q x y z a b := by
  by_contra! hn
  have he := completed x y z a b
  have hu := sq_nonneg (2*x-z)
  have hv := sq_nonneg (4*y-z)
  have hw := sq_nonneg z
  have ha := sq_nonneg a
  have hb := sq_nonneg b
  have hx : 2*x-z = 0 := sq_eq_zero_iff.mp (by linarith)
  have hy : 4*y-z = 0 := sq_eq_zero_iff.mp (by linarith)
  have hz : z = 0 := sq_eq_zero_iff.mp (by linarith)
  have ha' : a = 0 := sq_eq_zero_iff.mp (by linarith)
  have hb' : b = 0 := sq_eq_zero_iff.mp (by linarith)
  omega

/-- Every integral symmetric Gram matrix would give even polar cross terms. -/
theorem nonclassical : ¬ (2 : ℤ) ∣
    Q 1 0 1 0 0 - Q 1 0 0 0 0 - Q 0 0 1 0 0 := by decide +kernel

theorem anisotropic_residue :
    ∀ t : ZMod 29, t^2 ≠ -2 := by decide +kernel

theorem anisotropic_pair (u v : ZMod 29) (he : 2*u^2+v^2=0) : u = 0 ∧ v = 0 := by
  have : Fact (Nat.Prime 29) := ⟨by decide +kernel⟩
  by_cases hu : u = 0
  · exact ⟨hu,sq_eq_zero_iff.mp (by simpa [hu] using he)⟩
  exfalso
  apply anisotropic_residue (v/u)
  field_simp
  linear_combination he

theorem force_divisibility (u v w : ℤ) (he : 2*u^2+v^2=29*w) :
    29 ∣ u ∧ 29 ∣ v := by
  have hh := congrArg (fun t : ℤ ↦ (t : ZMod 29)) he
  have h0 : (29 : ZMod 29) = 0 := by decide +kernel
  push_cast at hh
  rw [h0, zero_mul] at hh
  obtain ⟨ha,hb⟩ := anisotropic_pair _ _ hh
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd u 29).mp ha,
    (ZMod.intCast_zmod_eq_zero_iff_dvd v 29).mp hb⟩

theorem reduced_table :
    ∀ s t : Fin 2, ∀ z : Fin 9, ∀ a : Fin 4, ∀ b : Fin 2,
      29*(2*s.val^2+t.val^2) + z.val^2 + 8*(a.val^2+5*b.val^2) ≠ 80 := by
  decide +kernel

theorem abs_bound {x : ℤ} {k : ℕ} (h : x^2 < (k:ℤ)^2) : x.natAbs < k := by
  have hu : |x| < (k:ℤ) := by nlinarith [sq_abs x, abs_nonneg x]
  rw [← Int.natCast_natAbs] at hu
  exact_mod_cast hu

theorem reduced_miss (s t z a b : ℤ) :
    29*(2*s^2+t^2) + z^2 + 8*(a^2+5*b^2) ≠ 80 := by
  intro he
  have hs := sq_nonneg s
  have ht := sq_nonneg t
  have hz := sq_nonneg z
  have ha := sq_nonneg a
  have hb := sq_nonneg b
  refine reduced_table ⟨s.natAbs,abs_bound (by norm_num; linarith)⟩
    ⟨t.natAbs,abs_bound (by norm_num; linarith)⟩ ⟨z.natAbs,abs_bound (by norm_num; linarith)⟩
    ⟨a.natAbs,abs_bound (by norm_num; linarith)⟩ ⟨b.natAbs,abs_bound (by norm_num; linarith)⟩ ?_
  apply Int.ofNat_inj.mp
  push_cast
  simpa only [sq_abs] using he

theorem miss290 : ¬ Represents 290 := by
  rintro ⟨x,y,z,a,b,he⟩
  have hh := completed x y z a b
  rw [he] at hh
  norm_num at hh
  obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := force_divisibility (2*x-z) (4*y-z)
    (80-z^2-8*(a^2+5*b^2)) (by linarith)
  rw [hs,ht] at hh
  exact reduced_miss s t z a b (by linarith)

end Escalator
end QuadraticFormsAndSpinorGenera

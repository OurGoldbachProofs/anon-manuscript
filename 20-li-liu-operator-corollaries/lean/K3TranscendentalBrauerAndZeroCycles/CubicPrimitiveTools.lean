import K3TranscendentalBrauerAndZeroCycles.CubicLocalGood

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace K3TranscendentalBrauerAndZeroCycles
namespace Cubic

def Primitive (x y z t : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬((p:ℤ) ∣ x ∧ (p:ℤ) ∣ y ∧ (p:ℤ) ∣ z ∧ (p:ℤ) ∣ t)

theorem clear_denominators {A B C : ℤ} (hs : Soluble (1 : ℚ) A B C) :
    Soluble (1 : ℤ) A B C := by
  obtain ⟨x,y,z,t,he,hn⟩ := hs
  obtain ⟨⟨r,hr⟩,h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ) (![x,y,z,t] : Fin 4 → ℚ)
  have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast mem_nonZeroDivisors_iff_ne_zero.mp hr
  have h' (i : Fin 4) : ∃ w : ℤ, (w:ℚ) = r * ![x,y,z,t] i := by
    obtain ⟨w,hw⟩ := h i
    refine ⟨w,?_⟩
    simpa [Algebra.smul_def] using hw
  obtain ⟨a,ha⟩ := h' 0
  obtain ⟨b,hb⟩ := h' 1
  obtain ⟨c,hc⟩ := h' 2
  obtain ⟨d,hd⟩ := h' 3
  simp at ha hb hc hd
  refine ⟨a,b,c,d,?_,?_⟩
  · apply Int.cast_injective (α := ℚ)
    push_cast
    rw [ha,hb,hc,hd]
    linear_combination (r:ℚ)^3 * he
  · by_contra! hz
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hz
    simp [hr0] at ha hb hc hd
    simp [ha,hb,hc,hd] at hn

def height (x y z t : ℤ) : ℕ := x.natAbs + y.natAbs + z.natAbs + t.natAbs

theorem primitive_point {A B C : ℤ} (hs : Soluble (1 : ℚ) A B C) :
    ∃ x y z t : ℤ, x^3+A*y^3+B*z^3+C*t^3 = 0 ∧ Primitive x y z t := by
  classical
  let P (n : ℕ) := ∃ x y z t : ℤ, x^3+A*y^3+B*z^3+C*t^3 = 0 ∧
    height x y z t = n ∧ 0 < n
  have hP : ∃ n, P n := by
    obtain ⟨x,y,z,t,he,hn⟩ := clear_denominators hs
    rw [one_mul] at he
    refine ⟨_,x,y,z,t,he,rfl,?_⟩
    unfold height
    simp only [← Int.natAbs_pos] at hn
    omega
  obtain ⟨x,y,z,t,he,hn,hpos⟩ := Nat.find_spec hP
  refine ⟨x,y,z,t,he,?_⟩
  rintro p hp ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩,⟨d,rfl⟩⟩
  have h : a^3 + A*b^3 + B*c^3 + C*d^3 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 (Nat.prime_iff_prime_int.mp hp).ne_zero)
    linear_combination he
  have eq : p * height a b c d = Nat.find hP := by
    simpa [height, mul_add,Int.natAbs_mul] using hn
  have hne : 0 < height a b c d := Nat.pos_of_mul_pos_left (eq.symm ▸ hpos)
  have hle := Nat.find_min' hP ⟨a,b,c,d,h,rfl,hne⟩
  exact (lt_mul_of_one_lt_left hne hp.one_lt).not_ge (eq.le.trans hle)

end Cubic
end K3TranscendentalBrauerAndZeroCycles

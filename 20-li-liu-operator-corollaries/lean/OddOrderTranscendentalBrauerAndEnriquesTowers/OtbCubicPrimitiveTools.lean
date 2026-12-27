import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbCubicLocalFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddOrderTranscendentalBrauerAndEnriquesTowers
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

/-- If the coefficient orders are 0, 2, 1, 0, a primitive solution
cannot vanish in either order-zero coordinate. -/
theorem force_unit {p : ℕ} (hp : p.Prime) {x y z t A B C : ℤ}
    (hn : Primitive x y z t) (ha : ¬ (p:ℤ) ∣ A) (hb : ¬ (p:ℤ) ∣ B)
    (e : x^3+(p:ℤ)^2*A*y^3+(p:ℤ)*B*z^3+C*t^3 = 0) : ¬ (p:ℤ) ∣ t := by
  let P : ℤ := p
  have pr : Prime P := Nat.prime_iff_prime_int.mp hp
  rintro ⟨v,rfl⟩
  have hx : P ∣ x := pr.dvd_of_dvd_pow (n := 3)
    ⟨-(P*A*y^3+B*z^3+C*P^2*v^3),by unfold P; linear_combination e⟩
  obtain ⟨s,rfl⟩ := hx
  have eq : P^2*s^3 + P*A*y^3 + B*z^3 + C*P^2*v^3 = 0 := by
    apply mul_left_cancel₀ pr.ne_zero
    unfold P at *
    linear_combination e
  have hz : P ∣ z := pr.dvd_of_dvd_pow (n := 3) ((pr.dvd_or_dvd
    (show P ∣ B*z^3 from ⟨-(P*s^3 + A*y^3 + C*P*v^3),by linear_combination eq⟩)).resolve_left hb)
  obtain ⟨w,rfl⟩ := hz
  have eq' : P*s^3 + A*y^3 + B*P^2*w^3 + C*P*v^3 = 0 := by
    apply mul_left_cancel₀ pr.ne_zero
    linear_combination eq
  have hy : P ∣ y := pr.dvd_of_dvd_pow (n := 3) ((pr.dvd_or_dvd
    (show P ∣ A*y^3 from ⟨-(s^3 + B*P*w^3 + C*v^3),by linear_combination eq'⟩)).resolve_left ha)
  exact hn p hp ⟨dvd_mul_right _ _, hy, dvd_mul_right _ _,dvd_mul_right _ _⟩

theorem list_unit {L : List ℕ} (h : Places L) : ¬(2:ℤ) ∣ (L.prod:ℤ) := by
  intro hd
  have e := (h 2 (prime_mem Nat.prime_two h (by exact_mod_cast hd))).2.1
  exact (by decide : ¬ 2%9 = 4) e

theorem list_split {L : List ℕ} (h : Places L) (hn : L.Nodup) {q : ℕ} (hq : q ∈ L) :
    ∃ m : ℤ, (L.prod:ℤ) = q*m ∧ ¬ (q:ℤ) ∣ m := by
  refine ⟨(L.erase q).prod,?_,?_⟩
  · exact_mod_cast (List.prod_erase hq).symm
  · intro hd
    have h' : Places (L.erase q) := fun p hp => h p (List.mem_of_mem_erase hp)
    exact hn.not_mem_erase (prime_mem (h q hq).1 h' (by exact_mod_cast hd))

end Cubic
end OddOrderTranscendentalBrauerAndEnriquesTowers

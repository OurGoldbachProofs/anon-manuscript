import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbFamilyValue

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Cubic


open Eisen

/-- Rebalance the fourth coefficient by replacing the fourth coordinate by twice itself
in the second congruence class. -/
def fourth (L : List ℕ) : ℤ :=
  if L.length % 3 = 1 then 4 else if L.length % 3 = 2 then 2 else 1

variable {L : List ℕ} {p : ℕ}

theorem fourth_cases (hk : ¬3 ∣ L.length) :
    (L.length % 3 = 1 ∧ fourth L = 4) ∨ (L.length % 3 = 2 ∧ fourth L = 2) := by
  unfold fourth
  split_ifs <;> omega

theorem adjusted {K : Type*} [Field K] [CharZero K] (hk : ¬3 ∣ L.length)
    (h : Family K L) : Soluble (1:K) (((L.prod:ℤ)^2 : ℤ) : K) (rad L) (fourth L) := by
  obtain ⟨x,y,z,t,he,hn⟩ := h
  rcases fourth_cases hk with ⟨hr,hu⟩|⟨hr,hu⟩
  · refine ⟨x,y,z,t,?_,hn⟩
    rw [Int.cast_pow,Int.cast_natCast]
    norm_num [rad,hu,hr] at he ⊢
    exact he
  · refine ⟨x,y,z,2*t,?_,by simpa using hn⟩
    rw [Int.cast_pow,Int.cast_natCast]
    norm_num [rad,hu,hr] at he ⊢
    linear_combination he

/-- Three digits suffice to force a unit coordinate at a prime occurring with
orders zero, two, one, zero. -/
theorem unit_precision_three {x y z t A B C : ℤ} (hp : p.Prime)
    (hn : ¬((p:ℤ) ∣ x ∧ (p:ℤ) ∣ y ∧ (p:ℤ) ∣ z ∧ (p:ℤ) ∣ t))
    (ha : ¬ (p:ℤ) ∣ A) (hb : ¬ (p:ℤ) ∣ B)
    (e : (p:ℤ)^3 ∣ x^3+(p:ℤ)^2*A*y^3+(p:ℤ)*B*z^3+C*t^3) : ¬ (p:ℤ) ∣ t := by
  let P : ℤ := p
  have pr : Prime P := Nat.prime_iff_prime_int.mp hp
  obtain ⟨r,hr⟩ := e
  rintro ⟨v,rfl⟩
  have hx : P ∣ x := pr.dvd_of_dvd_pow (n := 3)
    ⟨P^2*r-(P*A*y^3+B*z^3+C*P^2*v^3), by unfold P; linear_combination hr⟩
  obtain ⟨s,rfl⟩ := hx
  have eq : P^2*s^3 + P*A*y^3 + B*z^3 + C*P^2*v^3 = P^2*r := by
    apply mul_left_cancel₀ pr.ne_zero
    unfold P at *
    linear_combination hr
  have hz : P ∣ z := pr.dvd_of_dvd_pow (n := 3) ((pr.dvd_or_dvd
    (show P ∣ B*z^3 from ⟨P*r-(P*s^3 + A*y^3 + C*P*v^3),by linear_combination eq⟩)).resolve_left hb)
  obtain ⟨w,rfl⟩ := hz
  have eq' : P*s^3 + A*y^3 + B*P^2*w^3 + C*P*v^3 = P*r := by
    apply mul_left_cancel₀ pr.ne_zero
    linear_combination eq
  have hy : P ∣ y := pr.dvd_of_dvd_pow (n := 3) ((pr.dvd_or_dvd
    (show P ∣ A*y^3 from ⟨r-(s^3 + B*P*w^3 + C*v^3),by linear_combination eq'⟩)).resolve_left ha)
  exact hn ⟨dvd_mul_right _ _,hy,dvd_mul_right _ _,dvd_mul_right _ _⟩

variable {x y z t : ℤ}

theorem leading_two (h : Places L) (hk : ¬3 ∣ L.length)
    (hn : ¬(2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z ∧ 2 ∣ t))
    (he : (2:ℤ)^3 ∣ x^3+(L.prod:ℤ)^2*y^3+(rad L:ℤ)*z^3+fourth L*t^3) :
    ¬(2:ℤ) ∣ (L.prod:ℤ)*y := by
  have h1 : ¬(2:ℤ) ∣ 1 := by decide
  have hM := list_unit h
  have hy : ¬(2:ℤ) ∣ y := by
    obtain ⟨r,hr⟩ := he
    rw [rad,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hr
    rcases fourth_cases hk with ⟨h',hu⟩|⟨h',hu⟩
    · rw [h',hu] at hr
      apply unit_precision_three (x := x) (y := t) (z := z) (C := (L.prod:ℤ)^2)
        Nat.prime_two (by push_cast; tauto) h1 hM
      exact ⟨r,by rw [Nat.cast_ofNat]; linear_combination hr⟩
    · rw [h',hu] at hr
      apply unit_precision_three (x := x) (y := z) (z := t) (C := (L.prod:ℤ)^2)
        Nat.prime_two (by push_cast; tauto) hM h1
      exact ⟨r,by rw [Nat.cast_ofNat]; linear_combination hr⟩
  exact fun e => ((Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_or_dvd e).elim hM hy

theorem leading_split (h : Places L) (hn : L.Nodup) (hp : p ∈ L)
    (h0 : ¬((p:ℤ) ∣ x ∧ (p:ℤ) ∣ y ∧ (p:ℤ) ∣ z ∧ (p:ℤ) ∣ t))
    (he : (p:ℤ)^3 ∣ x^3+(L.prod:ℤ)^2*y^3+(rad L:ℤ)*z^3+fourth L*t^3) : ¬(p:ℤ) ∣ t := by
  have pr := (h p hp).1
  have qp := Nat.prime_iff_prime_int.mp pr
  obtain ⟨m,em,hm⟩ := list_split h hn hp
  have h2 : ¬(p:ℤ) ∣ 2 := by
    intro hd
    have h' := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (by exact_mod_cast hd)
    have h9 := (h p hp).2.1
    omega
  have hA : ¬ (p:ℤ) ∣ m^2 := fun e => hm (qp.dvd_of_dvd_pow e)
  have hB : ¬ (p:ℤ) ∣ m*2^(L.length%3) :=
    fun e => (qp.dvd_or_dvd e).elim hm fun f => h2 (qp.dvd_of_dvd_pow f)
  apply unit_precision_three (C := fourth L) pr h0 hA hB
  obtain ⟨r,hr⟩ := he
  rw [rad,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,em] at hr
  exact ⟨r,by linear_combination hr⟩

theorem rad_three (h : Places L) : ∃ a : ℚ_[3], a^3 = (rad L : ℚ_[3]) := by
  obtain ⟨x,hx⟩ := cube_mod_nine (a := (rad L : ℤ_[3])) (by rw [map_natCast]; exact twist_nine h)
  exact ⟨x, by simpa using congrArg PadicInt.Coe.ringHom hx⟩

end Cubic
end OddOrderTranscendentalBrauerAndEnriquesTowers
end

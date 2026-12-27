import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbCubicPrimitiveTools

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Cubic

variable {L : List ℕ}

theorem rebalance (hk : ¬3 ∣ L.length) (hs : Family ℚ L) :
    ∃ u : ℤ, ((2:ℤ)^(L.length%3) = 2 ∧ u = 4 ∨ (2:ℤ)^(L.length%3) = 4 ∧ u = 2) ∧
      Soluble (1 : ℚ) (((L.prod:ℤ)^2 : ℤ) : ℚ)
        (((L.prod:ℤ)*2^(L.length%3) : ℤ) : ℚ) u := by
  obtain ⟨x,y,z,t,e,hn⟩ := hs
  have hk' : L.length % 3 = 1 ∨ L.length % 3 = 2 := by omega
  rcases hk' with h|h
  · refine ⟨4, .inl ⟨by rw [h,pow_one],rfl⟩, x,y,z,t,?_,hn⟩
    norm_num [h] at e ⊢
    exact e
  · refine ⟨2, .inr ⟨by norm_num [h],rfl⟩, x,y,z,2*t,?_,?_⟩
    · push_cast at e ⊢
      norm_num [h] at e ⊢
      change x^3 + (L.map (Nat.cast : ℕ → ℚ)).prod^2*y^3 +
        (L.map (Nat.cast : ℕ → ℚ)).prod * 4*z^3 + 2*(2*t)^3 = 0
      linear_combination e
    · simpa using hn

theorem force_two {M b u x y z t : ℤ} (hM : ¬ 2 ∣ M)
    (hu : b = 2 ∧ u = 4 ∨ b = 4 ∧ u = 2) (hn : Primitive x y z t)
    (he : x^3 + M^2*y^3 + M*b*z^3 + u*t^3 = 0) : ¬2 ∣ M*y := by
  have h2 := Nat.prime_iff_prime_int.mp Nat.prime_two
  have h1 : ¬ (2:ℤ) ∣ 1 := by decide
  have h : ¬ 2 ∣ y := by
    rcases hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have hv : Primitive x t z y := by
        rintro p hp ⟨hx,ht,hz,hy⟩
        exact hn p hp ⟨hx,hy,hz,ht⟩
      exact force_unit (p := 2) (C := M^2) Nat.prime_two hv h1 hM
        (by push_cast; linear_combination he)
    · have hv : Primitive x z t y := by
        rintro p hp ⟨hx,hz,ht,hy⟩
        exact hn p hp ⟨hx,hy,hz,ht⟩
      exact force_unit (p := 2) (C := M^2) Nat.prime_two hv hM h1
        (by push_cast; linear_combination he)
  exact fun hd => (h2.dvd_or_dvd hd).elim hM h

theorem force_list {u x y z t : ℤ} (h : Places L) (hn : L.Nodup)
    (hup : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ u → p = 2)
    (hp : Primitive x y z t)
    (he : x^3 + (L.prod:ℤ)^2*y^3 + (L.prod:ℤ)*2^(L.length%3)*z^3 + u*t^3 = 0) :
    ∀ q ∈ L, (q:ℤ) ∣ 2*(L.prod:ℤ) ∧ ¬(q:ℤ) ∣ u*t := by
  intro q hq
  have pr := (h q hq).1
  have qp := Nat.prime_iff_prime_int.mp pr
  have h2 : q ≠ 2 := by
    intro e
    have hj := (h q hq).2.1
    rw [e] at hj
    exact (by decide : ¬ 2%9 = 4) hj
  have hq2 : ¬(q:ℤ) ∣ 2 := by
    intro hd
    exact h2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (by exact_mod_cast hd))
  obtain ⟨m,em,hm⟩ := list_split h hn hq
  refine ⟨⟨2*m,by rw [em]; ring⟩,?_⟩
  have hA : ¬ (q:ℤ) ∣ m^2 := fun e => hm (qp.dvd_of_dvd_pow e)
  have hB : ¬ (q:ℤ) ∣ m*2^(L.length%3) :=
    fun e => (qp.dvd_or_dvd e).elim hm fun f => hq2 (qp.dvd_of_dvd_pow f)
  have ht : ¬ (q:ℤ) ∣ t :=
    force_unit (C := u) pr hp hA hB (by rw [em] at he; linear_combination he)
  exact fun e => (qp.dvd_or_dvd e).elim (fun f => h2 (hup q pr f)) ht

theorem primitiveFamily {L : List ℕ} (h : Places L) (hn : L.Nodup) (hk : ¬3 ∣ L.length)
    (hs : Family ℚ L) :
    ∃ x y z t u v : ℤ, let M : ℤ := L.prod
                        let D : ℤ := M * 2^(L.length % 3)
                        x^3 + M^2*y^3 + D*z^3 + u*t^3 = 0 ∧ v^3 = M^2*u*D ∧
                        (∀ p : ℕ, p.Prime → ¬((p:ℤ) ∣ x ∧ (p:ℤ) ∣ y ∧ (p:ℤ) ∣ z ∧ (p:ℤ) ∣ t)) ∧
                        (¬(2:ℤ) ∣ M*y) ∧ (2:ℤ) ∣ u ∧ (2:ℤ) ∣ v ∧
                        (∀ q ∈ L, (q:ℤ) ∣ v ∧ ¬(q:ℤ) ∣ u*t) ∧
                        (∀ p : ℕ, p.Prime → (p:ℤ) ∣ u → p=2) := by
  obtain ⟨u,hu,hsol⟩ := rebalance hk hs
  obtain ⟨x,y,z,t,he,hp⟩ := primitive_point hsol
  have hup : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ u → p = 2 := by
    intro p pr hd
    apply (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp
    rcases hu with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · apply pr.dvd_of_dvd_pow (n := 2)
      norm_num
      exact_mod_cast hd
    · exact_mod_cast hd
  refine ⟨x,y,z,t,u,2*(L.prod:ℤ),he,?_,hp, force_two (list_unit h) hu hp he,?_,
    dvd_mul_right _ _, force_list h hn hup hp he,hup⟩
  · rcases hu with ⟨hb,rfl⟩|⟨hb,rfl⟩ <;> rw [hb] <;> ring
  · rcases hu with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide

end Cubic
end OddOrderTranscendentalBrauerAndEnriquesTowers

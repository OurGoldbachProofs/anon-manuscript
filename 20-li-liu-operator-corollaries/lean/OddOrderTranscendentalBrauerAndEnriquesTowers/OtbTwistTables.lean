import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbSupport

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Enriques
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem nine : ∀ d : ZMod 9, d=2 ∨ d=5 → ∀ x y z : ZMod 9,
    (∃ s, d*s^2=x*y+5*z^2) → (∃ t, d*t^2=5*(5*z^2-x^2-2*x*y-2*y^2)) →
    (∃ u, d*u^2=12*x^2+111*y^2+13*z^2) → x^2=0 ∧ y^2=0 ∧ z^2=0 := by decide +kernel

theorem five : ∀ x y z : ZMod 5, x*y+5*z^2=0 →
    (∃ t, 2*t^2=5*z^2-x^2-2*x*y-2*y^2) →
    12*x^2+111*y^2+13*z^2=0 → x=0 ∧ y=0 ∧ z=0 := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem eight : ∀ x y z : ZMod 8, (∃ s, s^2=x*y+5*z^2) →
    (∃ t, 5*t^2=5*z^2-x^2-2*x*y-2*y^2) → (∃ u, u^2=12*x^2+111*y^2+13*z^2) →
    x^2=1 ∨ (4*x=0 ∧ 4*y=0 ∧ 4*z=0) := by decide +kernel

theorem modDown (p : ℕ) (hp : p.Prime) (x : ℤ) (e : (x:ZMod (p^2))^2=0) :
    (p:ℤ) ∣ x := by
  rw [← Int.cast_pow,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow] at e
  exact (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow ((dvd_pow_self _ two_ne_zero).trans e)

theorem evenDown (x : ℤ) (e : 4*(x:ZMod 8)=0) : (2:ℤ) ∣ x := by
  obtain ⟨y,v⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (4*x) 8).mp (by simpa using e)
  refine ⟨y,?_⟩
  norm_num at v
  linarith

variable {d x y z : ℤ}

theorem atNine (m : Model d x y z) (h : d=2 ∨ d=5) : False := by
  obtain ⟨s,a⟩ := m.first
  obtain ⟨t,b⟩ := m.second
  obtain ⟨u,c⟩ := m.third
  have H := nine d (by rcases h with rfl|rfl <;> norm_num) x y z
    ⟨s,by simpa using congrArg (Int.castRingHom (ZMod 9)) a⟩
    ⟨t,by simpa using congrArg (Int.castRingHom (ZMod 9)) b⟩
    ⟨u,by simpa using congrArg (Int.castRingHom (ZMod 9)) c⟩
  exact m.prim 3 Nat.prime_three ⟨modDown 3 Nat.prime_three _ H.1,
    modDown 3 Nat.prime_three _ H.2.1,modDown 3 Nat.prime_three _ H.2.2⟩

theorem atFive (m : Model 10 x y z) : False := by
  obtain ⟨s,a⟩ := m.first
  obtain ⟨t,b⟩ := m.second
  obtain ⟨u,c⟩ := m.third
  have v : 2*t^2=5*z^2-x^2-2*x*y-2*y^2 := by linarith
  have zero : (10:ZMod 5)=0 := by decide
  exact modPrimitive m 5 (by decide) (five x y z
    (by simpa [zero] using congrArg (Int.castRingHom (ZMod 5)) a.symm)
    ⟨t,by simpa using congrArg (Int.castRingHom (ZMod 5)) v⟩
    (by simpa [zero] using congrArg (Int.castRingHom (ZMod 5)) c.symm))

theorem untwist (m : Model d x y z) : d=1 := by
  rcases fourCases m with h|h|h|h
  · exact h
  · exact (atNine m (.inl h)).elim
  · exact (atNine m (.inr h)).elim
  · subst d; exact (atFive m).elim

theorem ordinary (m : Model 1 x y z) : ∃ s t u : ℤ, s^2=x*y+5*z^2 ∧
    5*t^2=5*z^2-x^2-2*x*y-2*y^2 ∧ u^2=12*x^2+111*y^2+13*z^2 := by
  obtain ⟨s,a⟩ := m.first
  obtain ⟨t,b⟩ := m.second
  obtain ⟨u,c⟩ := m.third
  rw [one_mul] at b
  have h : Prime (5:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)
  obtain ⟨v,hv⟩ := h.dvd_of_dvd_pow (show 5 ∣ t^2 from ⟨_,b⟩)
  rw [hv] at b
  exact ⟨s,v,u,by simpa using a,by linarith,by simpa using c⟩

theorem oddFirst (m : Model 1 x y z) : (x:ZMod 2) ≠ 0 := by
  obtain ⟨s,t,u,a,b,c⟩ := ordinary m
  have H := eight x y z
    ⟨s,by simpa using congrArg (Int.castRingHom (ZMod 8)) a⟩
    ⟨t,by simpa using congrArg (Int.castRingHom (ZMod 8)) b⟩
    ⟨u,by simpa using congrArg (Int.castRingHom (ZMod 8)) c⟩
  intro v
  rcases H with H|H
  · obtain ⟨k,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp v
    push_cast at H
    exact (by decide +kernel : ∀ r : ZMod 8, (2*r)^2 ≠ 1) k H
  exact m.prim 2 Nat.prime_two ⟨evenDown _ H.1,evenDown _ H.2.1,evenDown _ H.2.2⟩
end Enriques
end OddOrderTranscendentalBrauerAndEnriquesTowers
end

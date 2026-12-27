import Mathlib
import EffectiveDiscriminantsAndMalle.QuadraticClassification

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveDiscriminantsAndMalle.Rabinowitsch

def value (m t : ℕ) : ℕ := t*t+t+m

/-- Replace a root by its nonnegative representative nearest to -1/2. -/
theorem fold_root (m a t : ℕ) (ha : 2 ≤ a) (hd : a ∣ value m t) :
    ∃ s, 2*s+1 ≤ a ∧ a ∣ value m s := by
  let r := t % a
  have he : r ≡ t [MOD a] := Nat.mod_modEq t a
  have hr : a ∣ value m r :=
    ((((he.mul he).add he).add (Nat.ModEq.refl m)).dvd_iff (dvd_refl a)).mpr hd
  by_cases h : 2*r+1 ≤ a
  · exact ⟨r,h,hr⟩
  have hl : r < a := Nat.mod_lt t (by omega)
  let s := a-1-r
  have hs : s+r+1 = a := by
    unfold s
    omega
  have hx : value m s + (s+r+1)*r = value m r + (s+r+1)*s := by
    unfold value
    ring
  rw [hs] at hx
  refine ⟨s, by omega, (Nat.dvd_add_iff_left (dvd_mul_right a r)).mpr ?_⟩
  rw [hx]
  exact dvd_add hr (dvd_mul_right _ _)

theorem small_divisor (m t : ℕ) (ht : t+2 ≤ m) (hn : ¬(value m t).Prime) :
    ∃ a, 2 ≤ a ∧ a < m ∧ ∃ u, a ∣ value m u := by
  have hv : 2 ≤ value m t := by
    unfold value
    omega
  have hl : value m t < m*m := by
    unfold value
    have e := Nat.mul_le_mul ht ht
    have e' := Nat.mul_le_mul_left m ht
    nlinarith only [e, e', ht]
  have hh := Nat.minFac_sq_le_self (by omega : 0 < value m t) hn
  rw [sq] at hh
  exact ⟨(value m t).minFac, (Nat.minFac_prime (by omega : value m t ≠ 1)).two_le,
    Nat.mul_self_lt_mul_self_iff.mp (lt_of_le_of_lt hh hl), t, Nat.minFac_dvd _⟩

theorem from_composite (m t : ℕ) (ht : t+2 ≤ m) (hn : ¬(value m t).Prime) :
    ∃ a b c, 2 ≤ a ∧ QuadraticClassification.Reduced (4*m-1) a b c 0 := by
  classical
  have hex := small_divisor m t ht hn
  let a := Nat.find hex
  obtain ⟨ha,ham,u,hu⟩ := show 2 ≤ a ∧ a < m ∧ ∃ u, a ∣ value m u from Nat.find_spec hex
  obtain ⟨s,hs,c,he⟩ := fold_root m a u ha hu
  have hc : 2 ≤ c := by
    unfold value at he
    by_contra h
    have hx := Nat.mul_le_mul_left a (show c ≤ 1 by omega)
    omega
  have hac : a ≤ c := by
    by_contra h
    have hmin : a ≤ c := Nat.find_min' hex ⟨hc, by omega, s, a, he.trans (Nat.mul_comm _ _)⟩
    omega
  refine ⟨a,2*s+1,c,ha,by omega,hs,hac,?_,.inl rfl⟩
  unfold value at he
  have em : 4*m-1+1 = 4*m := by omega
  nlinarith only [em,he]

def principal (m : ℕ) (hm : 1 ≤ m) : QuadraticClassification.Forms (4*m-1) :=
  ⟨(1,1,m,0), by
    change QuadraticClassification.Reduced (4*m-1) 1 1 m 0
    exact ⟨by decide, le_rfl, hm, by omega, .inl rfl⟩⟩

theorem prime_values (m : ℕ) (hm : 1 ≤ m)
    (hh : Nat.card (QuadraticClassification.Forms (4*m-1)) = 1) :
    ∀ t, t+2 ≤ m → (value m t).Prime := by
  intro t ht
  by_contra hn
  obtain ⟨a,b,c,ha,h⟩ := from_composite m t ht hn
  have hu := (Nat.card_eq_one_iff_unique.mp hh).1
  have ee : (⟨(a,b,c,0),h⟩ : QuadraticClassification.Forms (4*m-1)) = principal m hm :=
    hu.elim _ _
  have : a = 1 := congrArg (fun x => x.val.1) ee
  omega

theorem centre_odd {m a b c i : ℕ} (hm : 1 ≤ m)
    (h : QuadraticClassification.Reduced (4*m-1) a b c i) : ∃ t, b = 2*t+1 := by
  have he := h.2.2.2.1
  have hb : b*b%2 = b%2 := by
    rw [Nat.mul_mod]
    by_cases h0 : b%2 = 0
    · simp [h0]
    · simp [show b%2 = 1 by omega]
  rw [Nat.mul_assoc] at he
  exact ⟨b/2,by omega⟩

theorem unique_of_primes (m : ℕ) (hm : 1 ≤ m)
    (hp : ∀ t, t+2 ≤ m → 3*(2*t+1)*(2*t+1) ≤ 4*m-1 → (value m t).Prime)
    (x : QuadraticClassification.Forms (4*m-1)) : x = principal m hm := by
  rcases x with ⟨⟨a,b,c,i⟩,h⟩
  change QuadraticClassification.Reduced (4*m-1) a b c i at h
  obtain ⟨t,rfl⟩ := centre_odd hm h
  have hfirst := QuadraticClassification.first_bound h
  obtain ⟨ha,hb,hc,he,hi⟩ := h
  have e : a*c = value m t := by
    unfold value
    nlinarith only [he, show 4*m-1+1 = 4*m by omega]
  have ea : a = 1 := by
    by_contra hn
    have h2 : 2 ≤ a := by omega
    have hbound : t+2 ≤ m := by
      have hh := Nat.mul_le_mul hb (le_trans hb hc)
      unfold value at e
      by_cases ht : t = 0
      · subst t
        nlinarith only [e, Nat.mul_le_mul h2 (le_trans h2 hc)]
      nlinarith only [hh, e, show 1 ≤ t by omega, show 0 ≤ t*t by omega]
    have ht := Nat.mul_le_mul (Nat.mul_le_mul_left 3 hb) hb
    exact Nat.not_prime_of_mul_eq e hn (by omega) (hp t hbound (le_trans ht hfirst))
  have ht : t = 0 := by omega
  have ec : c = m := by simpa [ea,ht,value] using e
  have ei : i = 0 := by omega
  subst a t c i
  rfl

theorem short_criterion (m : ℕ) (hm : 1 ≤ m) :
    Nat.card (QuadraticClassification.Forms (4*m-1)) = 1 ↔
      ∀ t, t+2 ≤ m → 3*(2*t+1)*(2*t+1) ≤ 4*m-1 → (value m t).Prime := by
  refine ⟨fun hh t ht _ => prime_values m hm hh t ht, fun hp => Nat.card_eq_one_iff_unique.mpr ?_⟩
  have hu := unique_of_primes m hm hp
  exact ⟨⟨fun x y => (hu x).trans (hu y).symm⟩, ⟨principal m hm⟩⟩

theorem criterion (m : ℕ) (hm : 1 ≤ m) :
    Nat.card (QuadraticClassification.Forms (4*m-1)) = 1 ↔
      ∀ t, t+2 ≤ m → (value m t).Prime :=
  ⟨prime_values m hm, fun hp => (short_criterion m hm).mpr fun t ht _ => hp t ht⟩

theorem fundamental_of_unique (m : ℕ) (hm : 1 ≤ m)
    (hh : Nat.card (QuadraticClassification.Forms (4*m-1)) = 1) :
    ReducedForms.fundamental (4*m-1) := by
  have h4 : (4*m-1)%4 = 3 := by omega
  refine ⟨.inl h4, ?_⟩
  intro x hx he
  simp only [ReducedForms.base, h4, ↓reduceIte] at he
  obtain ⟨y,hy⟩ := Nat.dvd_iff_mod_eq_zero.mpr he
  have he4 := h4
  rw [hy,Nat.mul_mod (x*x) y] at he4
  have hy3 : y%4 = 3 := by
    rcases QuadraticClassification.square_mod_four x with h|h
    · simp [h] at he4
    · simpa [h] using he4
  let c := x*((y+1)/4)
  have hxc : x ≤ c := Nat.le_mul_of_pos_right x (by omega)
  have eqn : 4*x*c = 4*m-1 + x*x := by
    unfold c
    calc
      _ = x*x*(4*((y+1)/4)) := by ring
      _ = x*x*(y+1) := by rw [show 4*((y+1)/4) = y+1 by omega]
      _ = _ := by rw [hy, Nat.mul_add, Nat.mul_one]
  have hr : QuadraticClassification.Reduced (4*m-1) x x c 0 :=
    ⟨by omega, le_rfl, hxc, eqn, .inl rfl⟩
  have hu := (Nat.card_eq_one_iff_unique.mp hh).1
  have ee : (⟨(x,x,c,0),hr⟩ : QuadraticClassification.Forms (4*m-1)) = principal m hm :=
    hu.elim _ _
  have : x = 1 := congrArg (fun z => z.val.1) ee
  omega

end EffectiveDiscriminantsAndMalle.Rabinowitsch

#print axioms EffectiveDiscriminantsAndMalle.Rabinowitsch.fold_root
#print axioms EffectiveDiscriminantsAndMalle.Rabinowitsch.small_divisor
#print axioms EffectiveDiscriminantsAndMalle.Rabinowitsch.from_composite
#print axioms EffectiveDiscriminantsAndMalle.Rabinowitsch.prime_values
#print axioms EffectiveDiscriminantsAndMalle.Rabinowitsch.centre_odd
#print axioms EffectiveDiscriminantsAndMalle.Rabinowitsch.unique_of_primes
#print axioms EffectiveDiscriminantsAndMalle.Rabinowitsch.short_criterion
#print axioms EffectiveDiscriminantsAndMalle.Rabinowitsch.criterion
#print axioms EffectiveDiscriminantsAndMalle.Rabinowitsch.fundamental_of_unique
#print axioms EffectiveDiscriminantsAndMalle.Rabinowitsch.value
#print axioms EffectiveDiscriminantsAndMalle.Rabinowitsch.principal

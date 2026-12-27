import ListEdgeColoringPfaffianAndBurnsideSystems.LecSkewOrient

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Skew


variable {R E : Type} [CommRing R] {m : ℕ}

def incidence [Fintype E] (T : E → Bool → Slots m) (w : E → R) :
    Matrix (Slots m) (Slots m) R :=
  Matrix.of fun x y => ∑ e, ∑ b : Bool,
    if T e b = x ∧ T e (!b) = y then eps b * w e else 0

def endpoints (T : E → Bool → Slots m) (r : Fin m → E) (u : Slots m) :=
  T (r u.1) u.2

theorem permutation_sum (f : Slots m → Slots m) (u : R) :
    (∑ σ : Equiv.Perm (Slots m), Lec.Sign.signIn R (Equiv.Perm.sign σ) *
      (if f = ⇑σ then u else 0)) = parityOf R f * u := by
  by_cases h : Function.Bijective f
  · let τ := Equiv.ofBijective f h
    rw [Fintype.sum_eq_single τ]
    · change _ = parityOf R τ * u
      rw [parity_of_perm, ite_eq_left (show f = ⇑τ by rfl)]
    intro σ hσ
    rw [ite_eq_right _, mul_zero]
    exact fun he => hσ (Equiv.ext fun x => (congrFun he x).symm)
  rw [parity_of_bad _ h, zero_mul]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [ite_eq_right _, mul_zero]
  exact fun he => h (he.symm ▸ σ.bijective)

variable (T : E → Bool → Slots m) (w : E → R)

def slotTerm (σ : Equiv.Perm (Slots m)) (i : Fin m) (e : E) (b : Bool) : R :=
  if T e b = σ (i,false) ∧ T e (!b) = σ (i,true) then eps b * w e else 0

theorem slots_iff (σ : Equiv.Perm (Slots m)) (r : Fin m → E) (t : Fin m → Bool) :
    (∀ i, T (r i) (t i) = σ (i,false) ∧ T (r i) (!(t i)) = σ (i,true)) ↔
      endpoints T r ∘ turns t = ⇑σ := by
  constructor
  · intro h
    funext ⟨i,b⟩
    cases b
    · rw [Function.comp_apply, turns_false]
      exact (h i).1
    rw [Function.comp_apply, turns_true]
    exact (h i).2
  intro h i
  have h₀ := congrFun h (i,false)
  have h₁ := congrFun h (i,true)
  rw [Function.comp_apply, turns_false] at h₀
  rw [Function.comp_apply, turns_true] at h₁
  exact ⟨h₀,h₁⟩

theorem orientations (r : Fin m → E) (t : Fin m → Bool) :
    (∑ σ : Equiv.Perm (Slots m), Lec.Sign.signIn R (Equiv.Perm.sign σ) *
      ∏ i, slotTerm T w σ i (r i) (t i)) =
        parityOf R (endpoints T r) * ∏ i, w (r i) := by
  simp only [slotTerm, Fintype.prod_ite_zero, slots_iff, Finset.prod_mul_distrib]
  rw [permutation_sum, parity_comp, eps_sign, mul_assoc, ← mul_assoc
    (Sign.signIn R (Equiv.Perm.sign (turns t))) _ _, ← map_mul, Int.units_mul_self, map_one,
    one_mul]

variable [Fintype E]

theorem raw_incidence :
    raw (incidence T w) =
      (2 : R) ^ m * ∑ r : Fin m → E, parityOf R (endpoints T r) * ∏ i, w (r i) := by
  change (∑ σ : Equiv.Perm (Slots m), Sign.signIn R (Equiv.Perm.sign σ) *
    ∏ i, ∑ e, ∑ b, slotTerm T w σ i e b) = _
  simp only [Fintype.prod_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  simp only [orientations, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

end Lec.Skew


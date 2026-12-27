import ListEdgeColoringPfaffianAndBurnsideSystems.LecSkewAlternating
import ListEdgeColoringPfaffianAndBurnsideSystems.LecSignPfaffian

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Skew


variable {R : Type} [CommRing R] {m : ℕ}

def eps (b : Bool) : R := if b then -1 else 1

def bit (b : Bool) : Equiv.Perm Bool := if b then Equiv.swap false true else 1

def turns (t : Fin m → Bool) : Equiv.Perm (Slots m) :=
  Equiv.prodCongrRight (fun i => bit (t i))

theorem turns_false (t : Fin m → Bool) (i : Fin m) :
    turns t (i,false) = (i,t i) := by
  rw [turns, Equiv.prodCongrRight_apply]
  cases t i <;> simp [bit]

theorem turns_true (t : Fin m → Bool) (i : Fin m) :
    turns t (i,true) = (i,!(t i)) := by
  rw [turns, Equiv.prodCongrRight_apply]
  cases t i <;> simp [bit]

theorem eps_sign (t : Fin m → Bool) :
    (∏ i, eps (t i) : R) = Lec.Sign.signIn R (Equiv.Perm.sign (turns t)) := by
  rw [turns, Equiv.Perm.sign_prodCongrRight, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases t i
  · simp [eps, bit]
  simp [eps, bit, Equiv.Perm.sign_swap (show false ≠ true by decide), Lec.Sign.signIn]

def parityOf (R : Type) [CommRing R] (f : Slots m → Slots m) : R := by
  classical
  exact if h : Function.Bijective f then
    Lec.Sign.signIn R (Equiv.Perm.sign (Equiv.ofBijective f h)) else 0

theorem parity_of_perm (σ : Equiv.Perm (Slots m)) :
    parityOf R σ = Lec.Sign.signIn R (Equiv.Perm.sign σ) := by
  rw [parityOf, dite_eq_left σ.bijective,
    show Equiv.ofBijective σ σ.bijective = σ from Equiv.ext fun _ => rfl]

theorem parity_of_bad (f : Slots m → Slots m) (h : ¬ Function.Bijective f) :
    parityOf R f = 0 := by
  rw [parityOf, dite_eq_right h]

theorem parity_comp (f : Slots m → Slots m) (σ : Equiv.Perm (Slots m)) :
    parityOf R (f ∘ σ) = parityOf R f * Lec.Sign.signIn R (Equiv.Perm.sign σ) := by
  by_cases h : Function.Bijective f
  · let ρ := Equiv.ofBijective f h
    change parityOf R (σ.trans ρ) = parityOf R ρ * _
    rw [parity_of_perm, parity_of_perm, Equiv.Perm.sign_trans, map_mul]
  have hn : ¬Function.Bijective (f ∘ σ) := by
    intro hc
    apply h
    simpa [Function.comp_assoc] using hc.comp σ.symm.bijective
  rw [parity_of_bad _ hn, parity_of_bad _ h, zero_mul]

end Lec.Skew


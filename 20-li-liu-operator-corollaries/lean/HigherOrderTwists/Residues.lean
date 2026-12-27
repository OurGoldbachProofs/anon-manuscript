import HigherOrderTwists.Pencil
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherOrderTwists

open Finset
variable {p r : ℕ} [Fact p.Prime]

theorem same_digit (a b : ZMod (p^(r+1))) (h : ¬IsUnit (a-b)) :
    a.val % p = b.val % p := by
  have hp : Nat.Prime p := Fact.out
  let f := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero r)) (ZMod p)
  have e : f (a-b) = 0 := by
    rw [← ZMod.natCast_zmod_val (a-b)] at h ⊢
    rw [map_natCast,ZMod.natCast_eq_zero_iff]
    exact of_not_not (fun h' => h
      ((ZMod.isUnit_natCast_iff_not_dvd_pow hp (Nat.succ_pos r)).mpr h'))
  rw [map_sub, sub_eq_zero] at e
  rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b,
    map_natCast, map_natCast] at e
  simpa only [ZMod.val_natCast] using congrArg ZMod.val e

theorem prime_grid {R : Type} [CommRing R] (f : ZMod (p^(r+1)) →+* R)
    (s : Finset (ZMod (p^(r+1)))) : Separated s f (p^r) := by
  intro t _ ht
  rw [← card_range (p^r)]
  apply card_le_card_of_injOn (fun a => a.val / p)
  · intro a _
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (Fact.out : Nat.Prime p).pos).mpr
      (by simpa [pow_succ] using a.val_lt))
  · intro a ha b hb e
    have h : ¬ IsUnit (a-b) := fun hu => ht a ha b hb (by simpa using hu.map f)
    apply ZMod.val_injective
    change a.val / p = b.val / p at e
    calc
      _ = a.val % p + p * (a.val / p) := (Nat.mod_add_div _ _).symm
      _ = b.val := by rw [same_digit a b h,e,Nat.mod_add_div]

theorem laurent_count {R n : Type} [CommRing R] [Fintype n] [DecidableEq n]
    (f : ZMod (p^(r+1)) →+* R) (A : Matrix n n R)
    (us : List ((n → R) × (n → R))) (ts : List R)
    (len : ts.length = us.length) (z : R) (ok : ¬ z ∣ (pencil A us ts).det) :
    ∃ L : Finset (List (ZMod (p^(r+1)))), ((p-1)*p^r)^us.length ≤ L.card ∧
    ∀ v ∈ L, v.length = us.length ∧ (∀ i ∈ v, i ∈ (univ : Finset _)) ∧
      ¬ z ∣ (pencil A us (v.map f)).det := by
  have h := fitting_count univ f (prime_grid f univ) A us ts len z ok
  rw [card_univ, ZMod.card] at h
  rw [Nat.sub_mul, one_mul, ← pow_succ']
  exact h

theorem unit_grid_size (s : Finset (ZMod (p^(r+1))))
    (hs : ∀ a, a ∈ s ↔ IsUnit a) : (p-2)*p^r ≤ s.card - p^r := by
  classical
  have h := prime_grid (RingHom.id (ZMod (p^(r+1)))) univ (univ \ s)
    (subset_univ _) (by
      intro a ha b hb
      have ha' : p ∣ a.val := by
        by_contra h
        apply (mem_sdiff.mp ha).2
        apply (hs a).mpr
        rw [← ZMod.natCast_zmod_val a]
        exact (ZMod.isUnit_natCast_iff_not_dvd_pow Fact.out (Nat.succ_pos r)).mpr h
      have hb' : p ∣ b.val := by
        by_contra h
        apply (mem_sdiff.mp hb).2
        apply (hs b).mpr
        rw [← ZMod.natCast_zmod_val b]
        exact (ZMod.isUnit_natCast_iff_not_dvd_pow Fact.out (Nat.succ_pos r)).mpr h
      let f := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero r)) (ZMod p)
      intro hu
      have hh := hu.map f
      change IsUnit (f (a-b)) at hh
      rw [map_sub, ← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b,
        map_natCast,map_natCast,(ZMod.natCast_eq_zero_iff _ _).mpr ha',
        (ZMod.natCast_eq_zero_iff _ _).mpr hb',sub_zero] at hh
      exact not_isUnit_zero hh)
  rw [card_sdiff_of_subset (subset_univ s), card_univ, ZMod.card] at h
  have := pow_succ' p r
  rw [Nat.sub_mul]
  omega


theorem units_count {R n : Type} [CommRing R] [Fintype n] [DecidableEq n]
    (f : ZMod (p^(r+1)) →+* R) (A : Matrix n n R)
    (us : List ((n → R) × (n → R))) (ts : List R)
    (len : ts.length = us.length) (z : R) (ok : ¬ z ∣ (pencil A us ts).det) :
    ∃ L : Finset (List (ZMod (p^(r+1)))), ((p-2)*p^r)^us.length ≤ L.card ∧
    ∀ v ∈ L, v.length = us.length ∧ (∀ i ∈ v, IsUnit i) ∧
      ¬ z ∣ (pencil A us (v.map f)).det := by
  classical
  let s := univ.filter (fun i : ZMod (p^(r+1)) => IsUnit i)
  have hs : ∀ i, i ∈ s ↔ IsUnit i := by simp [s]
  obtain ⟨L,nL,h⟩ := fitting_count s f (prime_grid f s) A us ts len z ok
  refine ⟨L,le_trans (Nat.pow_le_pow_left (unit_grid_size s hs) _) nL,?_⟩
  intro v hv
  obtain ⟨a,b,c⟩ := h v hv
  exact ⟨a,fun i hi => (hs i).mp (b i hi),c⟩

end HigherOrderTwists

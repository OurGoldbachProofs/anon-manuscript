module
public import Mathlib

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Finset
namespace ZeroSumSliceRank

variable {q : ℕ} {A N : Type*}

theorem support_injection {B : Type*} (D : Finset (B × Fin (q-1))) (h : 0 < q)
    (he : ∀ x ∈ D, ∀ y ∈ D, x.1 = y.1) : D.card < q := by
  have inj : Set.InjOn Prod.snd D :=
    fun x hx y hy hxy => Prod.ext (he x hx y hy) hxy
  have hc := (card_image_of_injOn inj).symm.le.trans (card_le_univ _)
  rw [Fintype.card_fin] at hc
  omega

def bitVector (q : ℕ) (x : N → Bool) (i : N) : ZMod q := if x i then 1 else 0

theorem binary_constant (S : Finset A) (a : A → N → Bool)
    (hc : S.card ≤ q) (he : ∑ t ∈ S, bitVector q (a t) = 0) :
    ∀ x ∈ S, ∀ y ∈ S, a x = a y := by
  intro x hx y hy
  ext i
  let T := S.filter fun t => a t i
  have hd : q ∣ T.card := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hh := congrFun he i
    simpa only [bitVector, Finset.sum_apply, sum_boole, Pi.zero_apply] using hh
  rcases T.eq_empty_or_nonempty with hz | hz
  · have h := filter_eq_empty_iff.mp hz
    simp [h hx, h hy]
  have eq : T = S := eq_of_subset_of_card_le (filter_subset ..)
    (hc.trans (Nat.le_of_dvd (card_pos.mpr hz) hd))
  exact (filter_eq_self.mp eq x hx).trans (filter_eq_self.mp eq y hy).symm

theorem binary_lower (N : Type*) (hq : 1 < q)
    (T : Finset ((N → Bool) × Fin (q-1))) (ht : T.Nonempty) (hc : T.card ≤ q)
    (he : ∑ x ∈ T, bitVector q x.1 = 0) :
    T.card < q ∧ ∀ x ∈ T, x.1 = fun _ => false := by
  have lt := support_injection T (by omega) (binary_constant T Prod.fst hc he)
  refine ⟨lt, fun x hx => ?_⟩
  have eq := sum_congr (s₁ := T) rfl (fun y hy => congrArg (bitVector q)
    (binary_constant T Prod.fst hc he y hy x hx))
  rw [eq, sum_const] at he
  funext i
  apply Bool.eq_false_iff.mpr
  intro h
  have hv := congrFun he i
  have hd : q ∣ T.card := (ZMod.natCast_eq_zero_iff ..).mp
    (by simpa [bitVector, h, nsmul_eq_mul] using hv)
  exact lt.not_ge (Nat.le_of_dvd (card_pos.mpr ht) hd)

theorem davenport_lower [DecidableEq N] (hq : 1 < q)
    (S : Finset (N × Fin (q-1))) (hs : S.Nonempty) :
    (∑ x ∈ S, (fun i => if x.1 = i then (1 : ZMod q) else 0)) ≠ 0 := by
  intro e
  obtain ⟨x,hx⟩ := hs
  let T := S.filter fun y => y.1 = x.1
  have hn : T.Nonempty := ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
  have hd : q ∣ T.card := (ZMod.natCast_eq_zero_iff ..).mp
    (by simpa only [Finset.sum_apply, sum_boole, Pi.zero_apply] using congrFun e x.1)
  apply (support_injection T (by omega) ?_).not_ge (Nat.le_of_dvd (card_pos.mpr hn) hd)
  exact fun _ ha _ hb => (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm

theorem product_progression (hq : 2 < q) (x y z : N → Bool)
    (h : bitVector q x + bitVector q y = bitVector q z + bitVector q z) : x = z ∧ y = z := by
  have aux (i : N) : x i = z i ∧ y i = z i := by
    let b := fun t : Bool => if t then (1 : ℕ) else 0
    have e : (↑(b (x i)+b (y i)) : ZMod q) = ↑(b (z i)+b (z i)) := by
      simpa [b, bitVector, apply_ite (Nat.cast : ℕ → ZMod q)] using congrFun h i
    have le (a c : Bool) : b a + b c < q := by unfold b; split_ifs <;> omega
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (le ..), Nat.mod_eq_of_lt (le ..)] at e
    cases hx : x i <;> cases hy : y i <;> cases hz : z i <;> simp_all [b]
  exact ⟨funext fun i => (aux i).1, funext fun i => (aux i).2⟩

theorem coset_obstruction (K : Type*) [Field K] [Fintype K] (n : ℕ) :
    ∃ A B : Finset (K × (Fin n → K)), A.card = Fintype.card K ^ n ∧
      B.card = Fintype.card K ^ n ∧ ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ B, x+y+z ≠ 0 := by
  classical
  refine ⟨{0} ×ˢ univ, {1} ×ˢ univ, by simp, by simp, ?_⟩
  intro x hx y hy z hz e
  simp only [mem_product, mem_singleton] at hx hy hz
  simpa [hx.1, hy.1, hz.1] using congrArg Prod.fst e

end ZeroSumSliceRank

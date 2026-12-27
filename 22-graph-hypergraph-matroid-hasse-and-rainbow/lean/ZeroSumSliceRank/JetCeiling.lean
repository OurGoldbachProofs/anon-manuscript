module
public import Mathlib

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Finset
namespace ZeroSumSliceRank

open Polynomial
variable {K : Type*} [Field K]

def FlatAt (P : K[X]) (a : K) (m : ℕ) := ∀ j < m, (taylor a P).coeff j = 0

theorem flat_iff (P : K[X]) (a : K) (m : ℕ) : FlatAt P a m ↔ (X - C a)^m ∣ P := by
  unfold FlatAt
  rw [← X_pow_dvd_iff]
  constructor
  · rintro ⟨Q,h⟩
    refine ⟨(taylorEquiv a).symm Q, (taylorEquiv a).injective ?_⟩
    rw [map_mul, AlgEquiv.apply_symm_apply]
    change taylor a P = taylor a ((X - C a)^m) * Q
    rw [taylor_pow, taylor_X_sub_C, h]
  rintro ⟨Q,rfl⟩
  rw [taylor_mul, taylor_pow, taylor_X_sub_C]
  exact dvd_mul_right .. 

noncomputable def nodal (S : Finset K) (m : K → ℕ) := ∏ a ∈ S, (X - C a)^(m a)

theorem nodal_degree (S : Finset K) (m : K → ℕ) :
    (nodal S m).natDegree = ∑ a ∈ S, m a := by
  unfold nodal
  rw [natDegree_prod _ _ (fun a _ => pow_ne_zero _ (X_sub_C_ne_zero _))]
  simp [natDegree_pow]

theorem exact_ceiling (S : Finset K) (b : K) (hb : b ∉ S) (m : K → ℕ) :
    IsLeast {d : ℕ | ∃ P : K[X], P.eval b ≠ 0 ∧ (∀ a ∈ S, FlatAt P a (m a)) ∧
      P.natDegree = d} (∑ a ∈ S, m a) := by
  constructor
  · refine ⟨nodal S m, ?_, ?_, nodal_degree S m⟩
    · rw [nodal, eval_prod]
      apply prod_ne_zero_iff.mpr
      intro a ha
      rw [eval_pow, eval_sub, eval_X, eval_C]
      exact pow_ne_zero _ (sub_ne_zero.mpr fun e => hb (e.symm ▸ ha))
    intro a ha
    rw [flat_iff]
    exact dvd_prod_of_mem (fun a => (X - C a)^(m a)) ha
  rintro d ⟨P,hp,h,rfl⟩
  rw [← nodal_degree]
  apply natDegree_le_of_dvd _ (by intro e; simp [e] at hp)
  exact prod_dvd_of_coprime (fun _ _ _ _ e =>
    (pairwise_coprime_X_sub_C (Function.injective_id (α := K)) e).pow)
      fun a ha => (flat_iff ..).mp (h a ha)

theorem no_ring_delta (q p : ℕ) (hp : 1 < p) (hd : p ∣ q) (hlt : p < q)
    (P : (ZMod q)[X]) (h : P.eval 0 = 1) : P.eval (p : ZMod q) ≠ 0 ∧ (p : ZMod q) ≠ 0 := by
  let : Fact (1 < p) := ⟨hp⟩
  let f := ZMod.castHom hd (ZMod p)
  constructor
  · intro e
    have hh := eval₂_at_apply (p := P) f (p : ZMod q)
    rw [map_natCast, ZMod.natCast_self, e, map_zero] at hh
    have hz := eval₂_at_apply (p := P) f 0
    rw [map_zero, h, map_one, hh] at hz
    exact zero_ne_one hz
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun e => hlt.not_ge (Nat.le_of_dvd (by omega) e)

theorem carry_traps :
    (∀ P : (ZMod 4)[X], P.eval 0 = 1 → P.eval 2 ≠ 0) ∧
    (∀ P : (ZMod 8)[X], P.eval 0 = 1 → P.eval 2 ≠ 0) ∧
    (∀ P : (ZMod 9)[X], P.eval 0 = 1 → P.eval 3 ≠ 0) ∧
    (∀ P : (ZMod 25)[X], P.eval 0 = 1 → P.eval 5 ≠ 0) := by
  refine ⟨fun P h => ?_, fun P h => ?_, fun P h => ?_, fun P h => ?_⟩
  · simpa using (no_ring_delta 4 2 (by decide) (by decide) (by decide) P h).1
  · simpa using (no_ring_delta 8 2 (by decide) (by decide) (by decide) P h).1
  · simpa using (no_ring_delta 9 3 (by decide) (by decide) (by decide) P h).1
  · simpa using (no_ring_delta 25 5 (by decide) (by decide) (by decide) P h).1

end ZeroSumSliceRank

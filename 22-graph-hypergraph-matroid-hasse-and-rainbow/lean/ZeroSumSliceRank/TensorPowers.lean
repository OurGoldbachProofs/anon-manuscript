module
public import ZeroSumSliceRank.ColoredEquations
public import ZeroSumSliceRank.RationalRates

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Finset
namespace ZeroSumSliceRank

variable {A I G : Type*} [Fintype I] {n : ℕ}

theorem remove_factor {a b c : ℚ} (hb : 0 ≤ b)
    (h : ∀ m : ℕ, a^m ≤ c * b^m) : a ≤ b := by
  by_contra! hlt
  by_cases hz : b = 0
  · have := h 1
    simp [hz] at this
    linarith
  have hpos := lt_of_le_of_ne hb (Ne.symm hz)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt c ((one_lt_div hpos).mpr hlt)
  rw [div_pow, lt_div_iff₀ (pow_pos hpos _)] at hm
  exact hm.not_ge (h m)

theorem amplify [AddCommMonoid G] (D : Finset A) (v : I → A → Fin n → G) (b : Fin n → G)
    (h : Induced D (fun x => (∑ i, v i (x i)) = b)) (m : ℕ) :
    ∃ (E : Finset (Fin m → A)) (u : I → (Fin m → A) → Fin (n*m) → G)
      (z : Fin (n*m) → G), E.card = D.card^m ∧
        Induced E (fun x => (∑ i, u i (x i)) = z) := by
  let e : Fin n × Fin m ≃ Fin (n*m) := finProdFinEquiv
  refine ⟨Fintype.piFinset (fun _ => D),
    fun i a j => v i (a (e.symm j).2) (e.symm j).1, fun j => b (e.symm j).1,
    by simp [Fintype.card_piFinset], ?_⟩
  intro x hx
  have hh (t : Fin m) := h (fun i => x i t) (fun i => Fintype.mem_piFinset.mp (hx i) t)
  constructor
  · intro eq i j
    funext t
    apply (hh t).mp _ i j
    funext k
    simpa only [Finset.sum_apply, e.symm_apply_apply] using congrFun eq (e (k,t))
  intro eq
  funext j
  have hz := (hh (e.symm j).2).mpr (fun a b => congrFun (eq a b) _)
  simpa only [Finset.sum_apply] using congrFun hz (e.symm j).1

theorem field_power {K : Type*} [Field K] [Fintype K]
    (hi : 1 < Fintype.card I) (D : Finset A) (v : I → A → Fin n → K) (b : Fin n → K)
    (h : Induced D (fun x => (∑ i, v i (x i)) = b)) {x B : ℚ}
    (hx : Rate (Fintype.card K) (Fintype.card I) x B) : (D.card : ℚ) ≤ B^n := by
  apply remove_factor (c := Fintype.card I) (pow_nonneg hx.2.2.1 _)
  intro m
  obtain ⟨E, u, z, hc, he⟩ := amplify D v b h m
  rw [← pow_mul, ← Nat.cast_pow, ← hc]
  refine le_trans (Nat.cast_le.mpr (field_matching hi E u z he)) ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (rate_bound Fintype.card_pos (by omega) _ hx) (by positivity)

theorem cyclic_power {p : ℕ} [Fact p.Prime] (r : ℕ)
    (hi : 1 < Fintype.card I) (D : Finset A) (v : I → A → Fin n → ZMod (p^r))
    (b : Fin n → ZMod (p^r)) (h : Induced D (fun x => (∑ i, v i (x i)) = b)) {x B : ℚ}
    (hx : Rate (p^r) (Fintype.card I) x B) : (D.card : ℚ) ≤ B^n := by
  apply remove_factor (c := Fintype.card I) (pow_nonneg hx.2.2.1 _)
  intro m
  obtain ⟨E, u, z, hc, he⟩ := amplify D v b h m
  rw [← pow_mul, ← Nat.cast_pow, ← hc]
  refine le_trans (Nat.cast_le.mpr (cyclic_matching r hi E u z he)) ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left
    (rate_bound (pow_pos (Fact.out : p.Prime).pos r) (by omega) _ hx) (by positivity)

end ZeroSumSliceRank

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GeneralSkolemPositivity

def UltimatelyNonnegative (u : ℕ → ℝ) : Prop :=
  ∃ N, ∀ n ≥ N, 0 ≤ u n

/-- The cutoff uses a rational lower bound for c and a rational decay rate. -/
noncomputable def decayLimit (η c : ℝ) : ℕ := ⌈c⁻¹ / η⌉₊ + 1

theorem decay {η c : ℝ} (hη : 0 < η) (hc : 0 < c)
    {n : ℕ} (hn : decayLimit η c ≤ n) : Real.exp (-η * n) < c := by
  have h : c⁻¹ / η < (n : ℝ) :=
    (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr hn)
  have h' := (div_lt_iff₀ hη).mp h
  rw [neg_mul, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) hc]
  linarith only [h', Real.add_one_le_exp (η * n)]

/-- Arithmetic lower estimate and remainder on the normalized tail.
The last field is the recurrence of an open negative patch. -/
structure SimpleTail (X : Type*) (u : ℕ → ℝ) where
  F : X → ℝ
  orbit : ℕ → X
  η : ℝ
  c : ℝ
  N : ℕ
  rate : 0 < η
  factor : 0 < c
  small : ∀ n ≥ N, c * Real.exp (-η * n) ≤ |F (orbit n)|
  rest : ∀ n ≥ N, |u n - F (orbit n)| ≤ Real.exp (-2 * η * n)
  visits : ∀ x, F x < 0 → ∀ M : ℕ, ∃ n ≥ M, F (orbit n) ≤ F x / 2

variable {X : Type*} {u : ℕ → ℝ}

noncomputable def signLimit (T : SimpleTail X u) : ℕ := max T.N (decayLimit T.η T.c)

theorem simple_cutoff (T : SimpleTail X u) (h : ∀ x, 0 ≤ T.F x)
    {n : ℕ} (hn : signLimit T ≤ n) : 0 < u n := by
  obtain ⟨hn₀, hn₁⟩ := max_le_iff.mp hn
  have hmain := T.small n hn₀
  rw [abs_of_nonneg (h _)] at hmain
  have hrest := T.rest n hn₀
  rw [show -2 * T.η * n = -T.η * n + -T.η * n by ring, Real.exp_add] at hrest
  have he := mul_lt_mul_of_pos_right (decay T.rate T.factor hn₁) (Real.exp_pos (-T.η * n))
  linarith only [hmain, hrest, he, neg_le_abs (u n - T.F (T.orbit n))]

theorem negative_patch (T : SimpleTail X u) {x : X} (hx : T.F x < 0) (M : ℕ) :
    ∃ n ≥ M, u n < 0 := by
  have hrate : 0 < 2 * T.η := mul_pos (by norm_num) T.rate
  have hsize : 0 < -(T.F x / 2) := by linarith
  obtain ⟨n, hn, hv⟩ := T.visits x hx
    (max M (max T.N (decayLimit (2 * T.η) (-(T.F x / 2)))))
  obtain ⟨hm, hl⟩ := max_le_iff.mp hn
  obtain ⟨ha, hb⟩ := max_le_iff.mp hl
  have hs := decay hrate hsize hb
  rw [← neg_mul] at hs
  exact ⟨n, hm, by linarith only [hv, hs, T.rest n ha, le_abs_self (u n - T.F (T.orbit n))]⟩

theorem simple_ultimate (T : SimpleTail X u) :
    UltimatelyNonnegative u ↔ ∀ x, 0 ≤ T.F x := by
  constructor
  · rintro ⟨N, h⟩ x
    by_contra! hx
    obtain ⟨n, hn, hu⟩ := negative_patch T hx N
    exact hu.not_ge (h n hn)
  · exact fun h => ⟨signLimit T, fun _ hn => (simple_cutoff T h hn).le⟩

theorem simple_positivity (T : SimpleTail X u) :
    (∀ n, 0 ≤ u n) ↔ (∀ x, 0 ≤ T.F x) ∧ (∀ n < signLimit T, 0 ≤ u n) := by
  constructor
  · intro h
    exact ⟨(simple_ultimate T).mp ⟨0, fun n _ => h n⟩, fun n _ => h n⟩
  · rintro ⟨ht, hp⟩ n
    exact (lt_or_ge n (signLimit T)).elim (hp n) fun hn => (simple_cutoff T ht hn).le

theorem all_residues (u : ℕ → ℝ) (k L : ℕ) (hL : 0 < L) :
    (∀ n, 0 ≤ u n) ↔ (∀ n < k, 0 ≤ u n) ∧
      (∀ r : Fin L, ∀ n, 0 ≤ u (k + r.val + L*n)) := by
  constructor
  · exact fun h => ⟨fun n _ => h n, fun _ _ => h _⟩
  · rintro ⟨h, h'⟩ n
    rcases lt_or_ge n k with hl | hl
    · exact h n hl
    · have hz := h' ⟨(n-k)%L, Nat.mod_lt _ hL⟩ ((n-k)/L)
      simpa [add_assoc, Nat.mod_add_div, Nat.add_sub_of_le hl] using hz

theorem ultimate_residues (u : ℕ → ℝ) (k L : ℕ) (hL : 0 < L) :
    UltimatelyNonnegative u ↔
      ∀ r : Fin L, UltimatelyNonnegative (fun n => u (k + r.val + L*n)) := by
  constructor
  · rintro ⟨M, h⟩ r
    refine ⟨M, fun n hn => h _ ?_⟩
    have := Nat.le_mul_of_pos_left n hL
    omega
  · intro h
    choose N hn using h
    let M := Finset.univ.sup N
    refine ⟨k + L*M, ?_⟩
    intro n hlarge
    have hl : k ≤ n := by omega
    let r : Fin L := ⟨(n-k)%L, Nat.mod_lt _ hL⟩
    have hr : N r ≤ M := Finset.le_sup (f := N) (Finset.mem_univ _)
    have hq : M ≤ (n-k)/L := (Nat.le_div_iff_mul_le hL).mpr (by rw [mul_comm]; omega)
    have hz := hn r _ (hr.trans hq)
    simpa [r, add_assoc, Nat.mod_add_div, Nat.add_sub_of_le hl] using hz

#print axioms decay
#print axioms simple_cutoff
#print axioms negative_patch
#print axioms simple_ultimate
#print axioms simple_positivity
#print axioms all_residues
#print axioms ultimate_residues

end GeneralSkolemPositivity

module

public import StructuralGraphsAndMatroidFlow.SpecCharacteristic

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Matrix SimpleGraph
namespace StructuralGraphsAndMatroidFlow
namespace Spectral

/-- If the two nonprincipal eigenvalues have integral multiplicities,
the discriminant divides 225. The extraneous divisor 45 fails the square test. -/
theorem mooreFilter (d : ℕ) (hd : 2 ≤ d) (z : ℤ)
    (hz : z^2 * (4 * (d : ℤ) - 3) = ((d : ℤ)^2 - 2 * d)^2) :
    d = 2 ∨ d = 3 ∨ d = 7 ∨ d = 57 := by
  have hv : (4 * (d : ℤ) - 3) ∣ 225 := by
    refine ⟨256 * z^2 - (64 * (d : ℤ)^3 - 208 * (d : ℤ)^2 + 100 * d + 75), ?_⟩
    linear_combination -256 * hz
  have hl := Int.le_of_dvd (by decide : (0 : ℤ) < 225) hv
  have hdn : d ≤ 57 := by omega
  have hc : ∀ j : Fin 58, 2 ≤ j.val → (4 * (j.val : ℤ) - 3) ∣ 225 →
      j.val = 2 ∨ j.val = 3 ∨ j.val = 7 ∨ j.val = 12 ∨ j.val = 57 := by decide
  have he : d ≠ 12 := by
    intro he
    subst d
    norm_num at hz
    have hs : z ^ 2 = 320 := by omega
    have hlo : -17 ≤ z := by
      by_contra! hk
      nlinarith
    have hhi : z ≤ 17 := by
      by_contra! hk
      nlinarith
    nlinarith
  have := hc ⟨d, by omega⟩ hd hv
  dsimp at this
  tauto

theorem mooreDivisor (d : ℕ) (hd : 3 ≤ d) (z : ℤ)
    (hz : z^2 * (4 * (d : ℤ) - 3) = ((d : ℤ)^2 - 2 * d)^2) :
    ∃ s : ℕ, Odd s ∧ s ∣ 15 ∧ s ^ 2 + 3 = 4 * d := by
  rcases mooreFilter d (by omega) z hz with h | rfl | rfl | rfl
  · omega
  · exact ⟨3, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨15, by decide⟩

/-- Regular friendship graphs with degree at least two have degree exactly two. -/
lemma friendshipFilter (d : ℕ) (hd : 2 ≤ d) (z : ℤ)
    (hz : z^2 * ((d : ℤ) - 1) = (d : ℤ)^2) : d = 2 := by
  have hdiv : ((d : ℤ) - 1) ∣ 1 := by
    refine ⟨z^2 - (d + 1 : ℤ), ?_⟩
    linear_combination -hz
  have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hdiv
  omega

variable {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem mooreParameters {d : ℕ} (hd : 2 ≤ d)
    (h : G.IsSRGWith (Fintype.card V) d 0 1) :
    Fintype.card V = d^2 + 1 ∧
    ∃ z : ℤ, z^2 * (4 * (d : ℤ) - 3) = ((d : ℤ)^2 - 2 * d)^2 := by
  classical
  have hp := h.param_eq G Fintype.card_pos
  have hk := degree_lt_card_verts (G := G) (Classical.ofNonempty : V)
  rw [h.regular _] at hk
  simp only [Nat.sub_zero, mul_one] at hp
  rw [Nat.mul_sub, mul_one] at hp
  have hn : Fintype.card V = d^2 + 1 := by
    rw [sq]
    have : d * 2 ≤ d * d := by nlinarith
    omega
  refine ⟨hn, ?_⟩
  let s := Real.sqrt (4 * (d : ℝ) - 3)
  have hreal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hsq : s ^ 2 = 4 * (d : ℝ) - 3 := Real.sq_sqrt (by linarith)
  obtain ⟨m, k, _, _, hm⟩ := adjacencyCharpoly h (s := s) (t := 1) (by simp) (by rw [hsq]; ring)
  rw [hn] at hm
  push_cast at hm
  simp only [add_sub_cancel_right, one_mul] at hm
  refine ⟨(m : ℤ) - k, ?_⟩
  suffices ((m : ℝ) - k)^2 * (4 * (d : ℝ) - 3) =
      ((d : ℝ)^2 - 2 * d)^2 by exact_mod_cast this
  rw [← hsq, ← mul_pow, hm]

theorem friendshipParameters {d : ℕ} (hd : 2 ≤ d)
    (h : G.IsSRGWith (Fintype.card V) d 1 1) : Fintype.card V = 3 ∧ d = 2 := by
  classical
  have hp := h.param_eq G Fintype.card_pos
  have hk := degree_lt_card_verts (G := G) (Classical.ofNonempty : V)
  rw [h.regular _] at hk
  rw [Nat.sub_sub, Nat.mul_sub, mul_one] at hp
  have hn : Fintype.card V + d = d^2 + 1 := by
    rw [sq]
    have : d * 2 ≤ d * d := by nlinarith
    omega
  let s := Real.sqrt (4 * ((d : ℝ) - 1))
  have hreal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hsq : s ^ 2 = 4 * ((d : ℝ) - 1) := Real.sq_sqrt (by linarith)
  obtain ⟨m, hm⟩ := multiplicity G h s 0 (by simp) hs (by rw [hsq]; ring)
  have heq : d = 2 := by
    apply friendshipFilter d hd (2 * m - ((Fintype.card V : ℤ) - 1))
    suffices (2 * (m : ℝ) - ((Fintype.card V : ℝ) - 1))^2 * ((d : ℝ) - 1) =
        (d : ℝ)^2 by exact_mod_cast this
    have hw := congrArg (fun x : ℝ => x^2) hm
    rw [mul_pow, hsq] at hw
    linear_combination hw / 4
  exact ⟨by subst d; omega, heq⟩

end Spectral
end StructuralGraphsAndMatroidFlow

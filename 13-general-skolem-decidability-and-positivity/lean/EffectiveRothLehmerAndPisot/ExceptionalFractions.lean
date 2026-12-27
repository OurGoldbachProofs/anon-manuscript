module
public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveRothLehmerAndPisot

open Real

lemma strict_cutoff {L q η ε E : ℝ} (hq : 0 < q) (gap : η < ε)
    (low : exp (-L) * q ^ (-(2+η)) ≤ E) (hit : E < q ^ (-(2+ε))) :
    q < exp (L / (ε - η)) := by
  have both := low.trans_lt hit
  rw [rpow_def_of_pos hq, rpow_def_of_pos hq, ← exp_add, exp_lt_exp] at both
  apply (log_lt_iff_lt_exp hq).mp
  rw [lt_div_iff₀ (by linarith)]
  linarith only [both]

def candidates (Q P : ℕ) (test : ℤ → ℕ → Bool) : Finset (ℤ × ℕ) :=
  ((Finset.Icc (-(P : ℤ)) (P : ℤ)) ×ˢ Finset.Icc 1 Q).filter fun z => test z.1 z.2

noncomputable def approxError (α : ℂ) (p : ℤ) (q : ℕ) : ℝ := ‖α - (p : ℂ) / q‖

lemma numerator_box {p : ℤ} {q Q P : ℕ} (hq : 0 < q) (hQ : q ≤ Q)
    {α : ℂ} (hP : (1 + ‖α‖) * Q ≤ P) (he : approxError α p q < 1) :
    -(P : ℤ) ≤ p ∧ p ≤ (P : ℤ) := by
  have almost := norm_sub_le (α - (p : ℂ) / q) α
  rw [sub_right_comm, sub_self, zero_sub, norm_neg, norm_div] at almost
  change ‖α - (p : ℂ) / q‖ < 1 at he
  have normq : ‖(q:ℂ)‖ = (q:ℝ) := by simp
  rw [normq] at almost
  have le : ‖(p:ℂ)‖ ≤ (1 + ‖α‖) * (q:ℝ) :=
    (div_le_iff₀ (by positivity)).mp (by linarith)
  have le' : ‖(p:ℂ)‖ ≤ (P:ℝ) := le.trans ((mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hQ) (by positivity)).trans hP)
  apply abs_le.mp
  exact_mod_cast le'

theorem candidates_exact (α : ℂ) {η ε L : ℝ} (he : 0 < ε) (gap : η < ε)
    (lower : ∀ p : ℤ, ∀ q : ℕ, 0 < q → p.natAbs.Coprime q →
      exp (-L) * (q:ℝ) ^ (-(2+η)) ≤ approxError α p q)
    (Q P : ℕ) (hQ : exp (L / (ε - η)) ≤ Q) (hP : (1 + ‖α‖) * Q ≤ P)
    (test : ℤ → ℕ → Bool)
    (exactTest : ∀ p q, 0 < q → (test p q = true ↔
      p.natAbs.Coprime q ∧ approxError α p q < (q:ℝ) ^ (-(2+ε)))) (p : ℤ) (q : ℕ) :
    (p,q) ∈ candidates Q P test ↔
    0 < q ∧ p.natAbs.Coprime q ∧ approxError α p q < (q:ℝ) ^ (-(2+ε)) := by
  simp only [candidates, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, hq, _⟩, ht⟩
    exact ⟨hq, (exactTest p q hq).mp ht⟩
  · rintro ⟨hq,hc,ha⟩
    have hqq : q ≤ Q := Nat.cast_le (α := ℝ) |>.mp
      ((strict_cutoff (by positivity) gap (lower p q hq hc) ha).le.trans hQ)
    have h₁ : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from hq)
    have he' : approxError α p q < 1 := ha.trans_le (by
      simpa using rpow_le_rpow_of_exponent_le h₁ (show -(2+ε) ≤ 0 by linarith))
    exact ⟨⟨numerator_box hq hqq hP he', hq, hqq⟩, (exactTest p q hq).mpr ⟨hc,ha⟩⟩

#print axioms strict_cutoff
#print axioms numerator_box
#print axioms candidates_exact

end EffectiveRothLehmerAndPisot

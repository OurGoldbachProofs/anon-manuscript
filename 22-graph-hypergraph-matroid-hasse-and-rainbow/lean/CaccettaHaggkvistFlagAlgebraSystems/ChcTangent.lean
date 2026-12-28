import CaccettaHaggkvistFlagAlgebraSystems.ChcIndCSS
import CaccettaHaggkvistFlagAlgebraSystems.ChcDensity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

variable {V : Type} {A : V → V → Prop} {s : Finset V}

/-- The AM–GM supporting line at tanNum / den for the two-root gap count. -/
theorem tangent_bound {m g n u k : ℤ} (hc : num * n + den * k ≤ den * u + den * m)
    (hn : 0 ≤ n) (hg : m ^ 2 ≤ g) :
    0 ≤ den * den * g +
      n * (2 * tanNum) * (u * den - k * den - n * num) + n * n * (tanNum * tanNum) := by
  have h := mul_le_mul_of_nonneg_left hc (mul_nonneg hn
    (mul_nonneg (show (0 : ℤ) ≤ 2 by decide) tan_pos.le))
  linarith only [h, mul_le_mul_of_nonneg_left hg (sq_nonneg den),
    sq_nonneg (den * m - tanNum * n)]

theorem pair_capacity (ho : Oriented A) (ht : ¬ Triangle A) (hd : Dense num den A s)
    {t u : Finset V} (hts : t ⊆ s) (htu : t ⊆ u)
    (hsafe : ∀ w ∈ t, localOut A s w ⊆ u)
    (hbase : ∃ x ∈ s, localOut A s x ⊆ u) :
    0 ≤ den * den * (gaps A t : ℤ) +
      (s.card : ℤ) * (2 * tanNum) * ((u.card : ℤ) * den -
        (t.card : ℤ) * den - (s.card : ℤ) * num) +
      (s.card : ℤ) * s.card * (tanNum * tanNum) := by
  by_cases h : t.Nonempty
  · obtain ⟨w,hw,hg⟩ := css_local ho ht t h
    have hg' : ((localOut A t w).card : ℤ) ^ 2 ≤ (gaps A t : ℤ) := by exact_mod_cast hg
    exact tangent_bound (capacity den_pos.le hd (hts hw) htu (hsafe w hw)) (Int.natCast_nonneg _) hg'
  · obtain ⟨x,hx,hsub⟩ := hbase
    have hg : ((localOut A t x).card : ℤ) ^ 2 ≤ (gaps A t : ℤ) := by
      simp [Finset.not_nonempty_iff_eq_empty.mp h, localOut]
    exact tangent_bound (capacity den_pos.le hd hx htu hsub) (Int.natCast_nonneg _) hg

end Chc

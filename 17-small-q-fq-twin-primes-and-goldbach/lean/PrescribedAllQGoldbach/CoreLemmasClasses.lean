module
public import PrescribedAllQGoldbach.Defs
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

@[expose] public section
namespace PrescribedAllQGoldbach
noncomputable section

theorem forbiddenRoots {K : Type} [Field K] [DecidableEq K] (a : Kˣ) (H : K) :
    (∀ r : K, r ∉ ({0, -H / a.val} : Finset K) ↔ r ≠ 0 ∧ a.val*r + H ≠ 0) ∧
    ({0, -H / a.val} : Finset K).card = if H = 0 then 1 else 2 := by
  constructor
  · intro r
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, eq_div_iff a.ne_zero]
    rw [mul_comm r, eq_neg_iff_add_eq_zero]
  · by_cases h : H = 0
    · simp [h]
    · have hn : (0:K) ≠ -H / a.val := Ne.symm (div_ne_zero (neg_ne_zero.mpr h) a.ne_zero)
      simp [h,hn]

/-- CRT coordinates split each prime power into a residue digit and free higher digits. -/
theorem classCount {ι : Type} [Fintype ι] [DecidableEq ι]
    (q a : ℕ) (hq : 0 < q) (f extra : ι → ℕ)
    (bad : (i : ι) → Finset (Fin (q^f i))) :
    (Fintype.card (Fin (q^a) × ((i : ι) → Fin (q^extra i) × ↥((bad i)ᶜ))) : ℝ) =
      (q:ℝ)^(a + ∑ i, (extra i + f i)) *
      ∏ i, (1 - ((bad i).card:ℝ) / (q:ℝ)^f i) := by
  simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Fintype.card_coe,
    Finset.card_compl, Nat.cast_mul, Nat.cast_prod, Nat.cast_pow]
  rw [pow_add, ← Finset.prod_pow_eq_pow_sum, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have h : (bad i).card ≤ q^f i := by simpa using (bad i).card_le_univ
  rw [Nat.cast_sub h, Nat.cast_pow, pow_add]
  have hn : (q:ℝ)^f i ≠ 0 := by positivity
  field_simp

end
end PrescribedAllQGoldbach

module

public import SingmasterPascalAndErdosMoserSystems.SpmBinaryReduction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

theorem pair_cutoff (binary : BinaryHeightInput) (curves : PairHeightInput)
    {k l : ℕ} (hk : 2 ≤ k) (hl : k < l) :
    ∃ B : ℕ, ∀ n m : ℕ, 2*k ≤ n → 2*l ≤ m → n.choose k = m.choose l →
      m.choose l ≤ B := by
  rcases hk.eq_or_lt with rfl | h3
  · obtain ⟨B,b⟩ := fixed_quadratic binary hl
    exact ⟨B.choose l, fun n m hn hm e =>
      Nat.choose_le_choose l (b m n (by omega) (by omega) e)⟩
  obtain ⟨a,b,ha,h⟩ := curves k l h3 hl
  obtain ⟨B,hB⟩ := exists_nat_gt (Real.exp (b/a))
  refine ⟨B.choose l, fun n m hn hm e => Nat.choose_le_choose l ?_⟩
  have hlog : Real.log m ≤ b/a := (le_div_iff₀' ha).mpr (h n m hn hm e)
  have u := (Real.exp_le_exp.mpr hlog).trans hB.le
  rw [Real.exp_log (by exact_mod_cast (show 0 < m by omega))] at u
  exact_mod_cast u

/-- A single height bound simultaneously for every pair from a fixed
alphabet of columns. -/
theorem block_cutoff (binary : BinaryHeightInput) (curves : PairHeightInput) (K : ℕ) :
    ∃ T : ℕ, ∀ k l n m : ℕ, 2 ≤ k → k < l → l ≤ K →
      2*k ≤ n → 2*l ≤ m → n.choose k = m.choose l → m.choose l ≤ T := by
  have b : ∀ k l : ℕ, ∃ B : ℕ, 2 ≤ k → k < l → ∀ n m : ℕ, 2*k ≤ n → 2*l ≤ m →
      n.choose k = m.choose l → m.choose l ≤ B := by
    intro k l
    by_cases h : 2 ≤ k ∧ k < l
    · obtain ⟨B,e⟩ := pair_cutoff binary curves h.1 h.2
      exact ⟨B,fun _ _ => e⟩
    exact ⟨0,fun hk hl => False.elim (h ⟨hk,hl⟩)⟩
  choose B h using b
  let S := Finset.range (K+1)
  refine ⟨S.sup (fun k => S.sup (B k)), fun k l n m hk hl hK hn hm he => ?_⟩
  have a : k ∈ S := Finset.mem_range.mpr (by omega)
  have d : l ∈ S := Finset.mem_range.mpr (by omega)
  exact (h k l hk hl n m hn hm he).trans ((Finset.le_sup (f := B k) d).trans
    (Finset.le_sup (f := fun j => S.sup (B j)) a))

end Spm

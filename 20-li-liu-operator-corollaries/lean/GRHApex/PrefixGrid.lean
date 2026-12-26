module

/- Sharp full prefixes, using the grid of GRHDeep.BinaryArc and estimates from
   GRHApplications.ArcEnergy and Arc (Apache-2.0). -/
public import GRHDeep.BinaryArc

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApex.Full
noncomputable section
open GRHPillars GRHApplications Finset ArithmeticFunction

theorem norm_add_sq (z w : ℂ) : ‖z+w‖^2 ≤ 2 * (‖z‖^2 + ‖w‖^2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z w) 2).trans ?_
  nlinarith only [sq_nonneg (‖z‖ - ‖w‖)]

private theorem last_piece (hg : PrimitiveGRH) {N r b j : ℕ} {β : ℝ} (hN : 16 ≤ N)
    (hr : 1 ≤ r) (hu : r ≤ 2 * N.sqrt) (hb : b < r)
    (hβ : |β| ≤ 1 / (2 * (N.sqrt:ℝ) * r)) (hj : j ≤ N) (hl : 2*N.sqrt ≤ j) :
    ‖gridSum (j/4+1) j r b β‖^2 ≤
      8 * 10^36 * Real.log (3 * (N:ℝ))^4 * N.sqrt * j := by
  have hQ : 4 ≤ N.sqrt := Nat.le_sqrt.mpr hN
  have hq : (4:ℝ) ≤ N.sqrt := by exact_mod_cast hQ
  have hq0 : (0:ℝ) < N.sqrt := by linarith
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0:ℝ) < r := by linarith
  have h8 : (8:ℝ) ≤ j := by exact_mod_cast (show 8 ≤ j by omega)
  have hj0 : (0:ℝ) < j := by linarith
  have hlow : (j:ℝ)/4 ≤ ↑(j/4+1 : ℕ) := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show j ≤ (j/4+1)*4 by omega)
  have hδ : 1 / (2 * (N.sqrt:ℝ) * r) + 1 / (j:ℝ) ≤ 1/2 := by
    have ht := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 8)
      (show 8 ≤ 2 * (N.sqrt:ℝ) * r by nlinarith only [hq,hr1])
    linarith only [ht,one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 8) h8]
  have h := Arc.grid_arc (GRHDeep.Binary.grid_explicit hg j h8) hj0 hlow
    (by linarith : (j:ℝ) ≤ 2*j) hr (by exact_mod_cast hu.trans hl) hb
    (add_le_add_left hβ _) hδ
  have hj' : (j:ℝ) ≤ 4 * (N.sqrt:ℝ)^2 :=
    (Nat.cast_le.mpr hj).trans (Arc.scale (by omega))
  have hscale : (j:ℝ) / (2 * N.sqrt) + r ≤ 4 * N.sqrt := by
    have : (j:ℝ) / (2 * N.sqrt) ≤ 2 * N.sqrt := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hj']
    linarith only [this,show (r:ℝ) ≤ 2 * N.sqrt by exact_mod_cast hu]
  have hlog : 0 ≤ Real.log (3 * (j:ℝ)) := Real.log_nonneg (by linarith)
  refine h.trans ?_
  calc
    _ = 2 * 10^36 * Real.log (3 * (j:ℝ))^4 * (j / (2 * (N.sqrt:ℝ)) + r) * j := by
      field_simp
    _ ≤ 2 * 10^36 * Real.log (3 * (N:ℝ))^4 * (4 * N.sqrt) * j := by gcongr
    _ = _ := by ring

private theorem small_piece {N r b j : ℕ} (hN : 16 ≤ N) (hr : 1 ≤ r)
    (hb : b ∈ residues r) (β : ℝ) (hj : j ≤ N) (hu : j ≤ 2*N.sqrt) :
    ‖gridSum 1 j r b β‖^2 ≤ 10^38 * Real.log (3 * (N:ℝ))^4 * N.sqrt * j := by
  have hL := log_scale (show 1 ≤ N by omega)
  have hc := (centre_totient hr (mem_filter.mp hb).2).trans
    (div_le_self zero_le_one (by exact_mod_cast Nat.totient_pos.mpr hr))
  have h : ‖gridSum 1 j r b β‖ ≤ j * (2 * Real.log (3 * (N:ℝ))) := by
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (2 * Real.log (3 * (N:ℝ))) ?_).trans_eq ?_)
    · intro n hn
      obtain ⟨hn1,hnj⟩ := mem_Icc.mp hn
      have hp : (0:ℝ) < n := by exact_mod_cast hn1
      rw [norm_mul, Ar.norm_phase, mul_one]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Ar.norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg vonMangoldt_nonneg]
      have hle : (n:ℝ) ≤ N := by exact_mod_cast hnj.trans hj
      linarith only [hL,hc,vonMangoldt_le_log (n := n),
        Real.log_le_log hp (show (n:ℝ) ≤ 3*N by linarith)]
    · rw [Nat.card_Icc, Nat.add_sub_cancel,nsmul_eq_mul]
  have hu' : (j:ℝ) ≤ 2*N.sqrt := by exact_mod_cast hu
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  calc
    _ = 4 * Real.log (3 * (N:ℝ))^2 * j * j := by ring
    _ ≤ 4 * Real.log (3 * (N:ℝ))^4 * (2*N.sqrt) * j := by gcongr; norm_num
    _ = 8 * Real.log (3 * (N:ℝ))^4 * N.sqrt * j := by ring
    _ ≤ _ := by gcongr; norm_num

/-- All inner cutoffs use the same outer Farey approximation. The small
prefix stops below twice the outer square root. Quartering gives geometric
decay even after squaring the triangle inequality. -/
theorem prefix_grid (hg : PrimitiveGRH) {N r b : ℕ} {β : ℝ} (hN : 16 ≤ N)
    (hr : 1 ≤ r) (hu : r ≤ 2 * N.sqrt) (hb : b ∈ residues r)
    (hβ : |β| ≤ 1 / (2 * (N.sqrt:ℝ) * r)) (j : ℕ) (hj : j ≤ N) :
    ‖gridSum 1 j r b β‖^2 ≤ 10^38 * Real.log (3 * (N:ℝ))^4 * N.sqrt * j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases le_total j (2*N.sqrt) with h|h
    · exact small_piece hN hr hb β hj h
    have hQ : 4 ≤ N.sqrt := Nat.le_sqrt.mpr hN
    have h1 := ih (j/4) (by omega) (by omega)
    have h2 := last_piece hg hN hr hu (mem_range.mp (mem_filter.mp hb).1) hβ hj h
    have he : gridSum 1 j r b β = gridSum 1 (j/4) r b β + gridSum (j/4+1) j r b β := by
      have ha : Icc 1 j = Icc 1 (j/4) ∪ Icc (j/4+1) j := by
        ext n; simp only [mem_Icc, mem_union]; omega
      have hd : Disjoint (Icc 1 (j/4)) (Icc (j/4+1) j) := by
        rw [disjoint_left]
        intro n hn hm
        simp only [mem_Icc] at hn hm
        omega
      rw [gridSum, ha, sum_union hd]
      rfl
    rw [he]
    refine (norm_add_sq _ _).trans ?_
    have hp : (4:ℝ) * ↑(j/4 : ℕ) ≤ j := by exact_mod_cast Nat.mul_div_le j 4
    have ht : 0 ≤ Real.log (3 * (N:ℝ))^4 * N.sqrt := by positivity
    linarith only [h1,h2,mul_le_mul_of_nonneg_left hp ht,mul_nonneg ht (Nat.cast_nonneg (α := ℝ) j)]

end
end GRHApex.Full

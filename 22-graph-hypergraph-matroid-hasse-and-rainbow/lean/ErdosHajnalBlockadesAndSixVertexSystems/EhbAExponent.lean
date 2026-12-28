import ErdosHajnalBlockadesAndSixVertexSystems.EhbACycles
import ErdosHajnalBlockadesAndSixVertexSystems.EhbASmall

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V : Type} {H : SimpleGraph U} {G : SimpleGraph V} {c : ℝ}

/-- A finite obstruction to the unit-constant exponent. -/
theorem eh_exponent_bound [Fintype V] (h : HasEHWith H c) (hf : InducedFree H G)
    (hn : 1 < Fintype.card V) :
    c ≤ Real.log (homNum G) / Real.log (Fintype.card V) := by
  have hn' : (1 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have hp := Real.log_le_log (by positivity) ((ehWith_iff_num.mp h).2 G hf)
  rw [Real.log_rpow (by positivity)] at hp
  exact (le_div_iff₀ (Real.log_pos hn')).mpr hp

theorem cycle4_path_free : InducedFree (SimpleGraph.pathGraph 4) (SimpleGraph.cycleGraph 4) := by
  rintro ⟨e⟩
  have hc : ∀ x y z w : Fin 4,
      (SimpleGraph.cycleGraph 4).Adj x y → (SimpleGraph.cycleGraph 4).Adj y z →
      (SimpleGraph.cycleGraph 4).Adj z w → (SimpleGraph.cycleGraph 4).Adj x w := by
    decide +kernel
  have h := hc (e 0) (e 1) (e 2) (e 3)
  simp only [e.map_rel_iff, SimpleGraph.pathGraph_adj] at h
  exact (by decide : ¬ ((0 : Fin 4).val + 1 = (3 : Fin 4).val ∨
    (3 : Fin 4).val + 1 = (0 : Fin 4).val)) (h (by decide) (by decide) (by decide))

theorem path4_exponent_le (h : HasEHWith (SimpleGraph.pathGraph 4) c) :
    c ≤ 1 / 2 := by
  have hb := (ehWith_iff_num.mp h).2 _ cycle4_path_free
  rw [Fintype.card_fin, homNum_eq, cycle4_extrema.1, cycle4_extrema.2, max_self] at hb
  have he : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 4)).mp
    ((by simpa using hb : (4 : ℝ) ^ c ≤ 2).trans_eq he.symm)

theorem path4_exponent_optimal :
    IsGreatest {c : ℝ | HasEHWith (SimpleGraph.pathGraph 4) c} (1 / 2) :=
  ⟨path4_half, fun _ h => path4_exponent_le h⟩

noncomputable def pentagonExponent : ℝ := Real.log 2 / Real.log 5

theorem pentagon_positive : 0 < pentagonExponent :=
  div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

theorem pentagon_lt_half : pentagonExponent < 1 / 2 := by
  unfold pentagonExponent
  rw [div_lt_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 5)) (by norm_num), one_mul,
    mul_comm, ← Nat.cast_ofNat (n := 2), ← Real.log_pow]
  exact Real.log_lt_log (by norm_num) (by norm_num)

theorem pentagon_upper (h : HasEHWith H c) (hf : InducedFree H (SimpleGraph.cycleGraph 5)) :
    c ≤ pentagonExponent := by
  have hb := eh_exponent_bound h hf (by simp)
  simpa [homNum_eq, cycle5_extrema, pentagonExponent] using hb

theorem triangle_exponent_le (h : HasEHWith (SimpleGraph.completeGraph (Fin 3)) c) :
    c ≤ pentagonExponent :=
  pentagon_upper h cycle5_ramsey_obstruction.1

end Ehb

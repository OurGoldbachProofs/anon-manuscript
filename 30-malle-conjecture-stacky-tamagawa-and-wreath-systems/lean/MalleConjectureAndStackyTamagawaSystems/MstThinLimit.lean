import MalleConjectureAndStackyTamagawaSystems.MstInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {N M : ℝ → ℝ} {a c d : ℝ} {b e : ℕ}

theorem scaleRaise (a : ℝ) (hb : 0 < b) (he : b ≤ e) (X : ℝ) :
    malleScale a e X = malleScale a b X * Real.log X ^ (e - b) := by
  unfold malleScale
  rw [mul_assoc,← pow_add,show b - 1 + (e - b) = e - 1 by omega]

theorem thinDominance (hN : MalleAsymptotic N a b c) (h : b < e) :
    Filter.Tendsto (fun X => N X / malleScale a e X) Filter.atTop (nhds 0) := by
  have ht := (Filter.tendsto_pow_atTop (α := ℝ) (show e-b ≠ 0 by omega)).comp
    Real.tendsto_log_atTop
  have hr := hN.2.2.2.div_atTop ht
  apply hr.congr'
  exact Filter.Eventually.of_forall fun X => by
    simp only [Function.comp_apply, scaleRaise a hN.2.1 h.le]
    ring

theorem dominantCount (hN : MalleAsymptotic N a b c)
    (hM : MalleAsymptotic M a e d) (h : b < e) :
    MalleAsymptotic (fun X => N X + M X) a e d := by
  refine ⟨hM.1,hM.2.1,hM.2.2.1,?_⟩
  simpa only [zero_add,add_div] using (thinDominance hN h).add hM.2.2.2

theorem tiedCounts (hN : MalleAsymptotic N a b c) (hM : MalleAsymptotic M a b d) :
    MalleAsymptotic (fun X => N X + M X) a b (c+d) := by
  refine ⟨hM.1,hM.2.1,add_pos hN.2.2.1 hM.2.2.1,?_⟩
  simpa only [add_div] using hN.2.2.2.add hM.2.2.2

end MalleConjectureAndStackyTamagawaSystems

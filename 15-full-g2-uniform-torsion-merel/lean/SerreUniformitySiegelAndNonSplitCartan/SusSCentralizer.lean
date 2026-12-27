import SerreUniformitySiegelAndNonSplitCartan.SusSDiagonal
import SerreUniformitySiegelAndNonSplitCartan.SusSRoots

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Symplectic
variable {K : Type*} [Field K]

theorem eigenStep {T S : Quad K →ₗ[K] Quad K} {x y : Quad K} {c : K}
    (h : commutesKlingen T) (hS : klingen S) (hx : T x = c • x)
    (hs : S x = x + y) : T y = c • y := by
  have he := h S hS x
  rw [hs, map_add, hx, map_smul, hs, smul_add] at he
  exact add_left_cancel he

/-- Four test elements suffice to force a scalar endomorphism. -/
theorem klingenScalar {T : Quad K →ₗ[K] Quad K}
    (h : commutesKlingen T) {d : K} (hd : d ≠ 0) (hs : d ^ 2 ≠ 1) :
    ∃ c : K, ∀ x, T x = c • x := by
  let c := (T eD).2.2.2
  have hD : T eD = c • eD := lastEigen h hd hs
  have hA := eigenStep h rootAInside hD rootAStep
  have hAB := eigenStep h rootABInside hD rootABStep
  rw [map_add, hA, smul_add] at hAB
  have hB := add_left_cancel hAB
  have hC := eigenStep h rootCInside hB rootCStep
  refine ⟨c, fun x => ?_⟩
  conv_lhs => rw [fourExpand x]
  simp only [map_add, map_smul, hA, hB, hC, hD]
  simp only [smul_comm _ c, ← smul_add, ← fourExpand]

theorem klingenScalarIff {T : Quad K →ₗ[K] Quad K} {d : K}
    (hd : d ≠ 0) (hs : d ^ 2 ≠ 1) :
    commutesKlingen T ↔ ∃ c : K, ∀ x, T x = c • x := by
  refine ⟨fun h => klingenScalar h hd hs, ?_⟩
  rintro ⟨c, hc⟩ S _ x
  rw [hc, hc, map_smul]

theorem primeKlingenScalar {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {T : Quad (ZMod p) →ₗ[ZMod p] Quad (ZMod p)} (h : commutesKlingen T) :
    ∃ c : ZMod p, ∀ x, T x = c • x := by
  apply klingenScalar h (d := 2)
  · intro hz
    have hh := congrArg ZMod.val hz
    have hv : (2 : ZMod p).val = 2 := by
      simpa using ZMod.val_natCast_of_lt (n := p) (a := 2) (by omega)
    rw [hv, ZMod.val_zero] at hh
    contradiction
  · intro hy
    have hh := congrArg ZMod.val hy
    have hv : ((2 : ZMod p) ^ 2).val = 4 := by
      convert ZMod.val_natCast_of_lt (n := p) (a := 4) (by omega) using 2
      norm_num
    rw [hv, ZMod.val_one] at hh
    contradiction

end SerreUniformitySiegelAndNonSplitCartan.Symplectic

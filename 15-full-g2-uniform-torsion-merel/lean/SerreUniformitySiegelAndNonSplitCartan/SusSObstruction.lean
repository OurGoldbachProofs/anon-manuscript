import SerreUniformitySiegelAndNonSplitCartan.SusSCentralizer
import SerreUniformitySiegelAndNonSplitCartan.SusSGraph

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Symplectic
variable {K : Type*} [Field K]

def antiFour (T : Quad K →ₗ[K] Quad K) : Prop :=
  ∀ x y, altFour (T x) (T y) = -altFour x y

theorem antiFourScalar {c : K} {T : Quad K →ₗ[K] Quad K} (ht : ∀ x, T x = c • x) :
    antiFour T ↔ c ^ 2 = -1 := by
  constructor
  · intro ha
    have he := ha eA eD
    rw [ht, ht] at he
    simpa [altFour, eA, eD, sq] using he
  · intro hc x y
    rw [ht, ht]
    calc
      _ = c ^ 2 * altFour x y := by simp [altFour]; ring
      _ = _ := by rw [hc, neg_one_mul]

theorem klingenGraphStable (T : Quad K →ₗ[K] Quad K) :
    (∀ S : Quad K →ₗ[K] Quad K, klingen S →
      ∀ z ∈ T.graph, (S z.1, S z.2) ∈ T.graph) ↔ commutesKlingen T := by
  simp only [graphStable, commutesKlingen, eq_comm]

theorem klingenAntiExists {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    (∃ T : Quad (ZMod p) →ₗ[ZMod p] Quad (ZMod p), commutesKlingen T ∧ antiFour T) ↔
      p % 4 ≠ 3 := by
  constructor
  · rintro ⟨T, h, ha⟩
    obtain ⟨c, hc⟩ := primeKlingenScalar hp h
    exact ZMod.exists_sq_eq_neg_one_iff.mp ⟨c, ((antiFourScalar hc).mp ha).symm.trans (sq c)⟩
  · intro hp'
    obtain ⟨c, hc⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr hp'
    refine ⟨c • LinearMap.id, ?_, (antiFourScalar (c := c) (fun x => rfl)).mpr ?_⟩
    · intro S _ x
      simp
    · exact (sq c).trans hc.symm

theorem klingenAtMostTwo {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {T U : Quad (ZMod p) →ₗ[ZMod p] Quad (ZMod p)} (hT : commutesKlingen T)
    (hU : commutesKlingen U) (ha : antiFour T) (hb : antiFour U) :
    T = U ∨ T = -U := by
  obtain ⟨c, hc⟩ := primeKlingenScalar hp hT
  obtain ⟨d, hd⟩ := primeKlingenScalar hp hU
  have he := ((antiFourScalar hc).mp ha).trans ((antiFourScalar hd).mp hb).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with rfl | hneg
  · left
    exact LinearMap.ext (fun x => (hc x).trans (hd x).symm)
  · right
    apply LinearMap.ext
    intro x
    rw [hc, LinearMap.neg_apply, hd, hneg, neg_smul]

end SerreUniformitySiegelAndNonSplitCartan.Symplectic

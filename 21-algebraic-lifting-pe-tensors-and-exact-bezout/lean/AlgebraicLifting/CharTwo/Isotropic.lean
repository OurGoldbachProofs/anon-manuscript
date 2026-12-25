import AlgebraicLifting.CharTwo.Closed

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

-- Generalizes the endpoint proof of AlgebraicLifting.CharTwo.Graph to arbitrary isotropic subspaces.
namespace AlgebraicLifting.CharTwo.Transfer.Restricted
open AlgebraicLifting.CharTwo.Graph
variable {K : Type} [Field K] {k : ℕ}

def pairing (W : Matrix (Fin k) (Fin k) K) (e : Fin k → K)
    (C : Fin k → V K ≃ₗ[K] V K) (v w : Fin k → V K) (i : Fin k) : K :=
  pair (C i (v i)) (C i (row (W i) w)) +
  pair (C i (row (W i) v)) (C i (w i)) +
  e i * pair (C i (v i)) (C i (w i))

structure System (K : Type) [Field K] (k : ℕ) where
  e : Fin k → K
  s : Fin k → K
  W : Matrix (Fin k) (Fin k) K
  C : Fin k → V K ≃ₗ[K] V K
  L : Submodule K (Fin k → V K)
  iso : ∀ v ∈ L, ∀ w ∈ L, ∑ i, pairing W e C v w i = 0

namespace System
variable (D : System K k)
def Aligned (v : Fin k → V K) : Prop := v ∈ D.L

def Satisfies (i : Fin k) (t : K) (v : Fin k → V K) : Prop :=
  D.C i (row (D.W i) v) = (A (D.s i) (D.e i) t).mulVec (D.C i (v i))

def Good (z : Fin k → K) : Prop :=
  ∀ v : Fin k → V K, D.Aligned v → (∀ i, D.Satisfies i (z i) v) → v = 0

theorem aligned_linear {v w : Fin k → V K} (hv : D.Aligned v) (hw : D.Aligned w) (x y : K) :
    D.Aligned (x • v + y • w) := by
  exact D.L.add_mem (D.L.smul_mem _ hv) (D.L.smul_mem _ hw)

theorem satisfies_linear {v w : Fin k → V K} {i : Fin k} {t : K}
    (hv : D.Satisfies i t v) (hw : D.Satisfies i t w) (x y : K) :
    D.Satisfies i t (x • v + y • w) := by
  unfold Satisfies at *
  rw [row_linear, map_add, map_smul, map_smul, hv, hw]
  simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul,
    Matrix.mulVec_add, Matrix.mulVec_smul]

def contribution := pairing D.W D.e D.C

/-- If one endpoint fails, a witness for that failure has nonzero projection
at this place. This uses the original zero-kernel parameter. -/
theorem witness {z : Fin k → K} (hz : D.Good z) {i : Fin k} {t : K}
    (h : ¬D.Good (Function.update z i t)) :
    ∃ v : Fin k → V K, D.Aligned v ∧ (∀ j, j ≠ i → D.Satisfies j (z j) v) ∧
      D.Satisfies i t v ∧ D.C i (v i) ≠ 0 := by
  unfold Good at h
  push Not at h
  obtain ⟨v, hv, ha, hn⟩ := h
  have ho : ∀ j, j ≠ i → D.Satisfies j (z j) v := by
    intro j hj
    simpa [Function.update_of_ne hj] using ha j
  have hi : D.Satisfies i t v := by simpa using ha i
  refine ⟨v, hv, ho, hi, ?_⟩
  intro hf
  apply hn
  refine hz v hv fun j => ?_
  by_cases hj : j = i
  · subst j
    simpa [Satisfies, hf] using hi
  · exact ho j hj

variable [CharP K 2]

theorem localPair {v w : Fin k → V K} (hv : D.Aligned v) (hw : D.Aligned w)
    {z : Fin k → K} {i : Fin k}
    (hv' : ∀ j, j ≠ i → D.Satisfies j (z j) v)
    (hw' : ∀ j, j ≠ i → D.Satisfies j (z j) w) :
    D.contribution v w i = 0 := by
  have h : ∑ j, D.contribution v w j = 0 := D.iso v hv w hw
  rw [Finset.sum_eq_single i] at h
  · exact h
  · intro j _ hji
    unfold contribution pairing
    rw [show D.C j (row (D.W j) v) = _ from hv' j hji,
        show D.C j (row (D.W j) w) = _ from hw' j hji]
    exact samePair _ _ _ _ _
  · simp

theorem selectEndpoint {z : Fin k → K} (hz : D.Good z) (i : Fin k) :
    D.Good (Function.update z i 0) ∨ D.Good (Function.update z i 1) := by
  by_contra! h
  obtain ⟨v, hv, hv', hv0, av⟩ := D.witness hz h.1
  obtain ⟨w, hw, hw', hw1, bw⟩ := D.witness hz h.2
  have hp := D.localPair hv hw hv' hw'
  unfold Satisfies at hv0 hw1
  unfold contribution pairing at hp
  rw [hv0, hw1, endpointPair] at hp
  obtain ⟨c, hc⟩ := rescale bw hp
  let u := (1 + z i) • v + (z i * c) • w
  have hu : D.C i (u i) = mix (z i) (D.C i (v i)) := by
    simp only [u, Pi.add_apply, Pi.smul_apply, map_add, map_smul, mul_smul, hc, mix]
  have hm : u = 0 := by
    refine hz u (D.aligned_linear hv hw _ _) fun j => ?_
    by_cases hj : j = i
    · subst j
      unfold Satisfies
      rw [hu, row_linear, map_add, map_smul, map_smul, hv0, hw1, mul_smul,
        ← graphInterpolate, ← hc, Matrix.mulVec_smul]
    · exact D.satisfies_linear (hv' j hj) (hw' j hj) _ _
  apply mix_ne_zero _ av
  rw [← hu, hm]
  simp

end System

variable [CharP K 2]

theorem binaryDescent (D : System K k) (h : ∃ z, D.Good z) :
    ∃ b : Fin k → ZMod 2, D.Good (fun i => if b i = 0 then 0 else 1) := by
  have p (S : Finset (Fin k)) :
      ∃ z : Fin k → K, D.Good z ∧ ∀ i ∈ S, z i = 0 ∨ z i = 1 := by
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨z, hz⟩ := h
      exact ⟨z, hz, by simp⟩
    | @insert i S hi ih =>
      obtain ⟨z, hz, hb⟩ := ih
      have hex : ∃ t : K, D.Good (Function.update z i t) ∧ (t = 0 ∨ t = 1) := by
        rcases D.selectEndpoint hz i with h0 | h1
        · exact ⟨0, h0, Or.inl rfl⟩
        · exact ⟨1, h1, Or.inr rfl⟩
      obtain ⟨t, ht, ht'⟩ := hex
      refine ⟨Function.update z i t, ht, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with hji | hj
      · subst j
        simpa using ht'
      · rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
        exact hb j hj
  classical
  obtain ⟨z, hz, hb⟩ := p Finset.univ
  let b : Fin k → ZMod 2 := fun i => if z i = 0 then 0 else 1
  have heq : (fun i => if b i = 0 then (0 : K) else 1) = z := by
    funext i
    rcases hb i (Finset.mem_univ _) with h0 | h1
    · simp [b, h0]
    · simp [b, h1]
  exact ⟨b, by rw [heq]; exact hz⟩

end AlgebraicLifting.CharTwo.Transfer.Restricted

import Char2Symplectic.Universal.GraphAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Universal.Graph

variable {K : Type*} [Field K] {k : ℕ}

theorem row_linear (l : Fin k → K) (v w : Fin k → V K) (x y : K) :
    row l (x • v + y • w) = x • row l v + y • row l w := by
  simp only [row, Finset.smul_sum, Pi.add_apply, Pi.smul_apply, smul_add,
    Finset.sum_add_distrib, smul_comm (l _) x, smul_comm (l _) y]

theorem pair_row_left (l : Fin k → K) (v : Fin k → V K) (b : V K) :
    pair (row l v) b = ∑ i, l i * pair (v i) b := by
  simp [row, pair, Finset.sum_apply, Finset.sum_mul, Finset.sum_add_distrib, mul_add, mul_assoc]

theorem pair_row_right (l : Fin k → K) (a : V K) (w : Fin k → V K) :
    pair a (row l w) = ∑ j, l j * pair a (w j) := by
  simp [row, pair, Finset.sum_apply, Finset.mul_sum, Finset.sum_add_distrib, mul_add, mul_left_comm]

namespace Data
variable (D : Data K k)

def Aligned (v : Fin k → V K) : Prop := ∃ c : K, row D.e v = c • D.line

def Satisfies (i : Fin k) (t : K) (v : Fin k → V K) : Prop :=
  D.C i (row (D.W i) v) = (A (D.s i) (D.e i) t).mulVec (D.C i (v i))

def Good (z : Fin k → K) : Prop :=
  ∀ v : Fin k → V K, D.Aligned v → (∀ i, D.Satisfies i (z i) v) → v = 0

theorem aligned_linear {v w : Fin k → V K} (hv : D.Aligned v) (hw : D.Aligned w) (x y : K) :
    D.Aligned (x • v + y • w) := by
  obtain ⟨a, ha⟩ := hv
  obtain ⟨b, hb⟩ := hw
  exact ⟨x * a + y * b, by rw [row_linear, ha, hb, smul_smul, smul_smul, add_smul]⟩

theorem satisfies_linear {v w : Fin k → V K} {i : Fin k} {t : K}
    (hv : D.Satisfies i t v) (hw : D.Satisfies i t w) (x y : K) :
    D.Satisfies i t (x • v + y • w) := by
  unfold Satisfies at *
  rw [row_linear, map_add, map_smul, map_smul, hv, hw]
  simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul,
    Matrix.mulVec_add, Matrix.mulVec_smul]

def contribution (v w : Fin k → V K) (i : Fin k) : K :=
  pair (D.C i (v i)) (D.C i (row (D.W i) w)) +
  pair (D.C i (row (D.W i) v)) (D.C i (w i)) +
  D.e i * pair (D.C i (v i)) (D.C i (w i))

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

theorem totalPair (v w : Fin k → V K) :
    ∑ i, D.contribution v w i = pair (row D.e v) (row D.e w) := by
  rw [pair_row_left]
  simp only [contribution, D.symp, pair_row_left, pair_row_right, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => D.W i j * pair (v j) (w i)),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  simp_rw [← add_mul, D.reciprocity, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib]
  simp [mul_assoc, Finset.mul_sum, CharTwo.add_cancel_right]

theorem localPair {v w : Fin k → V K} (hv : D.Aligned v) (hw : D.Aligned w)
    {z : Fin k → K} {i : Fin k}
    (hv' : ∀ j, j ≠ i → D.Satisfies j (z j) v)
    (hw' : ∀ j, j ≠ i → D.Satisfies j (z j) w) :
    D.contribution v w i = 0 := by
  have h := D.totalPair v w
  rw [Finset.sum_eq_single i] at h
  · obtain ⟨a, ha⟩ := hv
    obtain ⟨b, hb⟩ := hw
    rw [h, ha, hb, pair_smul_left, pair_smul_right]
    simp [pair, mul_comm (D.line 1) (D.line 0), CharTwo.add_self_eq_zero]
  · intro j _ hji
    unfold contribution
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
  unfold contribution at hp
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

end Data

variable [CharP K 2]

theorem binaryDescent (D : Data K k) (h : ∃ z, D.Good z) :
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

#print axioms Data.totalPair
#print axioms Data.localPair
#print axioms Data.selectEndpoint
#print axioms binaryDescent

#print axioms row_linear
#print axioms pair_row_left
#print axioms pair_row_right
#print axioms Data.aligned_linear
#print axioms Data.satisfies_linear
#print axioms Data.witness

end Char2Symplectic.Universal.Graph

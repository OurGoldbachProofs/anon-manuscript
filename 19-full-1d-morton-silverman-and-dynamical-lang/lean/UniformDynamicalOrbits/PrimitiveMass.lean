import Mathlib
import UniformDynamicalOrbits.Obstructions

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace UniformDynamicalOrbits.PrimitiveMass

variable {V : Type*}

/-- Counting measure of a finite set of places. -/
noncomputable def mass (w : V → ℝ) (T : Finset V) := ∑ v ∈ T, w v

theorem massMono {A B : Finset V} {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (sub : A ⊆ B) : mass w A ≤ mass w B :=
  Finset.sum_le_sum_of_subset_of_nonneg sub (fun v _ _ => hw v)

theorem simpleMass (T : Finset V) (ord : V → ℕ) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) (pos : ∀ v ∈ T, 0 < ord v) :
    2 * mass w T - (∑ v ∈ T, (ord v : ℝ) * w v) ≤
      mass w (T.filter (fun v => ord v = 1)) := by
  unfold mass
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro v hv
  split
  · rename_i h
    rw [h, Nat.cast_one]
    linarith
  · rename_i h
    have ho : 2 ≤ (ord v : ℝ) := by
      exact_mod_cast (show 2 ≤ ord v from by have := pos v hv; omega)
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right ho (hw v))

theorem freshMass [DecidableEq V] (T old : Finset V) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    {C L : ℝ} (ht : L ≤ mass w T) (ho : mass w old ≤ C) :
    L - C ≤ mass w (T \ old) := by
  have hu : T ⊆ T \ old ∪ old := by
    intro v hv
    by_cases h : v ∈ old <;> simp [h, hv]
  have h := massMono hw hu
  unfold mass at h ht ho ⊢
  rw [Finset.sum_union (Finset.disjoint_left.mpr (fun _ h hm =>
    (Finset.mem_sdiff.mp h).2 hm))] at h
  linarith

theorem simpleSurplus [DecidableEq V] (T old : Finset V) (ord : V → ℕ) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) (pos : ∀ v ∈ T, 0 < ord v) {Y E : ℝ}
    (rad : 5 * Y - E ≤ mass w T) (full : (∑ v ∈ T, (ord v : ℝ) * w v) ≤ 8 * Y + E)
    (past : mass w old ≤ Y + E) :
    Y - 4 * E ≤ mass w ((T.filter (fun v => ord v = 1)) \ old) := by
  have h := freshMass _ old hw (simpleMass T ord hw pos) past
  linarith

theorem ordinarySurplus [DecidableEq V] (T old : Finset V) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) {Y E : ℝ} (rad : 5 * Y - E ≤ mass w T)
    (past : mass w old ≤ Y + E) : 4 * Y - 2 * E ≤ mass w (T \ old) := by
  linarith [freshMass T old hw rad past]

theorem geometricTail {d A : ℝ} (hd : 2 ≤ d) (ha : 0 ≤ A) (m : ℕ) :
    (∑ i ∈ Finset.range m, d^i * A) ≤ d^m * A := by
  induction m with
  | zero => simpa using ha
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hp : 0 ≤ d^m * A := mul_nonneg (pow_nonneg (by linarith) _) ha
    linarith [mul_le_mul_of_nonneg_right hd hp]

theorem distantCost [DecidableEq V] (previous : ℕ → Finset V) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    {d A : ℝ} (hd : 2 ≤ d) (ha : 0 ≤ A) (m : ℕ)
    (single : ∀ i < m, mass w (previous i) ≤ d^i * A) :
    mass w ((Finset.range m).biUnion previous) ≤ d^m * A := by
  have h : ∀ s : Finset ℕ, mass w (s.biUnion previous) ≤ ∑ i ∈ s, mass w (previous i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [mass]
    | @insert a s has ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert has]
      have hu : (∑ i ∈ previous a ∪ s.biUnion previous, w i) +
          (∑ i ∈ previous a ∩ s.biUnion previous, w i) =
          (∑ i ∈ previous a, w i) + ∑ i ∈ s.biUnion previous, w i :=
        Finset.sum_union_inter
      have hn : 0 ≤ ∑ i ∈ previous a ∩ s.biUnion previous, w i :=
        Finset.sum_nonneg (fun i _ => hw i)
      unfold mass at *
      linarith
  exact (h _).trans ((Finset.sum_le_sum (fun i hi =>
    single i (Finset.mem_range.mp hi))).trans (geometricTail hd ha m))

theorem acquirePrime [DecidableEq V] (T old : Finset V) (w : V → ℝ)
    (contact : ℕ → V → Prop) (n : ℕ)
    (present : ∀ v ∈ T, contact n v)
    (cover : ∀ v ∈ T, ∀ i < n, contact i v → v ∈ old)
    (positive : 0 < mass w (T \ old)) :
    ∃ v ∈ T, Obstructions.Fresh contact n v := by
  obtain ⟨v, hv⟩ := Finset.nonempty_of_ne_empty (s := T \ old) (by
    intro he
    simp [mass, he] at positive)
  obtain ⟨hT, hn⟩ := Finset.mem_sdiff.mp hv
  exact ⟨v, hT, present v hT, fun i hi h => hn (cover v hT i hi h)⟩

theorem primitiveUnion (contact : ℕ → V → Prop) (I U : Finset ℕ) (support : Finset V)
    (sub : I ⊆ U) (listed : ∀ i ∈ U, ∀ v, contact i v → v ∈ support)
    (supply : ∀ i ∈ I, ∃ v, Obstructions.Fresh contact i v) : I.card ≤ support.card := by
  classical
  by_cases h : Nonempty V
  swap
  · have hem : I = ∅ := Finset.eq_empty_of_forall_notMem (fun i hi =>
      h ⟨(supply i hi).choose⟩)
    simp [hem]
  choose! p hp using supply
  apply Finset.card_le_card_of_injOn p
  · exact fun i hi => listed i (sub hi) _ (hp i hi).1
  · intro i hi j hj he
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim ((hp j hj).2 i h (he ▸ (hp i hi).1))
    · exact h
    · exact False.elim ((hp i hi).2 j h (he.symm ▸ (hp j hj).1))

end UniformDynamicalOrbits.PrimitiveMass

#print axioms UniformDynamicalOrbits.PrimitiveMass.massMono
#print axioms UniformDynamicalOrbits.PrimitiveMass.simpleMass
#print axioms UniformDynamicalOrbits.PrimitiveMass.freshMass
#print axioms UniformDynamicalOrbits.PrimitiveMass.simpleSurplus
#print axioms UniformDynamicalOrbits.PrimitiveMass.ordinarySurplus
#print axioms UniformDynamicalOrbits.PrimitiveMass.geometricTail
#print axioms UniformDynamicalOrbits.PrimitiveMass.distantCost
#print axioms UniformDynamicalOrbits.PrimitiveMass.acquirePrime
#print axioms UniformDynamicalOrbits.PrimitiveMass.primitiveUnion

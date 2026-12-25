import Char2Symplectic.Universal.GraphLift

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Universal.Graph.Data
variable {K : Type*} [Field K] {k : ℕ} (D : Data K k)

theorem row_smul (l : Fin k → K) (v : Fin k → V K) (c : K) :
    row l (c • v) = c • row l v := by
  simpa using row_linear l v v c 0

theorem satisfies_smul {i : Fin k} {t : K} {v : Fin k → V K} (hv : D.Satisfies i t v)
    (c : K) : D.Satisfies i t (c • v) := by
  simpa using D.satisfies_linear hv hv c 0

/-- Normalize the output before choosing the common support. -/
theorem normalized {z : Fin k → K} (h : ¬D.Good z) :
    ∃ (v : Fin k → V K) (b : Bool), v ≠ 0 ∧ (∀ i, D.Satisfies i (z i) v) ∧
      row D.e v = if b then D.line else 0 := by
  unfold Good at h
  push Not at h
  obtain ⟨v, ⟨a, ha⟩, hv, hn⟩ := h
  by_cases h0 : a = 0
  · exact ⟨v, false, hn, hv, by simp [ha, h0]⟩
  · refine ⟨a⁻¹ • v, true, smul_ne_zero (inv_ne_zero h0) hn,
      fun i => D.satisfies_smul (hv i) _, ?_⟩
    simp [row_smul, ha, h0]

/-- Keep the unused parameters, so that no projection estimate is needed. -/
def outside (S : Finset (Fin k)) (z : Fin k → Kˣ) : ↥(Sᶜ) → K := fun i => z i

variable [CharP K 2]

theorem zeroType {v : Fin k → V K} {i : Fin k} {z : K} (hi : D.e i = 0) (hs : D.s i = 0)
    (hz : z ≠ 0) (hv : D.Satisfies i z v) (hn : v i ≠ 0) : row (D.W i) v ≠ 0 := by
  intro hu
  apply hn
  apply (D.C i).injective
  rw [map_zero]
  apply graphDisjoint (s := D.s i) (e := D.e i) hz
  unfold Satisfies at hv
  rw [← hv, hu, map_zero, hi, hs]
  ext j
  fin_cases j <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem oneType (hs : ∀ i, D.e i = 0 → D.s i = 0)
    (hW : ∀ i j, D.e i = 0 → D.e j = 0 → D.W i j = 0)
    {z : Fin k → Kˣ} {v : Fin k → V K} (hn : v ≠ 0)
    (hv : ∀ i, D.Satisfies i (z i) v) :
    ∃ i, v i ≠ 0 ∧ D.e i ≠ 0 := by
  by_contra! h
  apply hn
  funext i
  by_contra hi
  have hei := h i hi
  apply D.zeroType hei (hs i hei) (z i).ne_zero (hv i) hi
  unfold row
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : v j = 0
  · rw [hj, smul_zero]
  · rw [hW i j hei (h j hj), zero_smul]

theorem support_of_solution (he : ∀ i, D.e i ^ 2 = D.e i) (hs : ∀ i, D.e i = 0 → D.s i = 0)
    {S : Finset (Fin k)} {z : Fin k → Kˣ} {v : Fin k → V K}
    (hS : ∀ i, i ∈ S ↔ v i ≠ 0) (hv : ∀ i, D.Satisfies i (z i) v) :
    D.OnSupport S v := by
  refine ⟨fun i hi => of_not_not (fun hn => hi ((hS i).mpr hn)), fun i hi => ?_⟩
  refine ⟨?_, fun hei => D.zeroType hei (hs i hei) (z i).ne_zero (hv i) ((hS i).mp hi)⟩
  rw [show D.C i (row (D.W i) v) = _ from hv i]
  exact graphQuadric _ _ _ _ (he i)

theorem recover {S : Finset (Fin k)} {z w : Fin k → Kˣ} {v : Fin k → V K}
    (hS : ∀ i ∈ S, v i ≠ 0) (hz : ∀ i, D.Satisfies i (z i) v)
    (hw : ∀ i, D.Satisfies i (w i) v) (ho : outside S z = outside S w) : z = w := by
  funext i
  apply Units.ext
  by_cases hi : i ∈ S
  · by_contra h
    have he : D.C i (v i) = 0 :=
      graphDisjoint h ((hz i).symm.trans (hw i))
    exact hS i hi ((D.C i).injective (by rwa [map_zero]))
  · exact congrFun ho ⟨i, Finset.mem_compl.mpr hi⟩

theorem recover_scaled {S : Finset (Fin k)} {z w : Fin k → Kˣ} {v u : Fin k → V K}
    (hS : ∀ i ∈ S, v i ≠ 0) (hz : ∀ i, D.Satisfies i (z i) v)
    (hw : ∀ i, D.Satisfies i (w i) u) (ho : outside S z = outside S w)
    {c d : Kˣ} (h : (c : K) • v = (d : K) • u) : z = w := by
  refine D.recover (v := (c : K) • v) (fun i hi => smul_ne_zero c.ne_zero (hS i hi))
    (fun i => D.satisfies_smul (hz i) _) ?_ ho
  rw [h]
  exact fun i => D.satisfies_smul (hw i) _

variable [Fintype K]

/-- Two free copies of the parameters and one common scalar. The outside
coordinates are retained independently, so the encoding is injective. -/
theorem copyInjection (he : ∀ i, D.e i ^ 2 = D.e i) (hs : ∀ i, D.e i = 0 → D.s i = 0)
    (S : Finset (Fin k)) (Z : Finset (Fin k → Kˣ)) (v : Z → Fin k → V K) (a : V K)
    (hn : ∀ z, v z ≠ 0) (hS : ∀ z i, i ∈ S ↔ v z i ≠ 0)
    (hv : ∀ z : Z, ∀ i, D.Satisfies i (z.val i) (v z))
    (ha : ∀ z, row D.e (v z) = a) :
    Z.card ^ 2 * (Fintype.card K - 1) ≤
      Fintype.card K ^ (2 * (k - S.card)) * Nat.card (D.Copies S) := by
  classical
  have hsupp (z : Z) (c : Kˣ) : D.OnSupport S ((c : K) • v z) := by
    refine D.support_of_solution (z := z.val) he hs (fun i => ?_)
      (fun i => D.satisfies_smul (hv z i) _)
    rw [hS z]
    simp [c.ne_zero]
  let enc : Z × Z × Kˣ → ((↥(Sᶜ) → K) × (↥(Sᶜ) → K)) × D.Copies S :=
    fun p => ⟨⟨outside S p.1, outside S p.2.1⟩,
      ⟨((p.2.2 : K) • v p.1, (p.2.2 : K) • v p.2.1), hsupp _ _, hsupp _ _, by
        simp only [row_smul, ha, ← smul_add]
        rw [show a + a = 0 by ext i; simp [CharTwo.add_self_eq_zero], smul_zero]⟩⟩
  have hinj : Function.Injective enc := by
    rintro ⟨z, w, c⟩ ⟨z', w', d⟩ h
    have h1 : outside S z.val = outside S z'.val := congrArg (fun p => p.1.1) h
    have h2 : outside S w.val = outside S w'.val := congrArg (fun p => p.1.2) h
    have h3 : (c : K) • v z = (d : K) • v z' := congrArg (fun p => p.2.val.1) h
    have h4 : (c : K) • v w = (d : K) • v w' := congrArg (fun p => p.2.val.2) h
    have hzz : z = z' := Subtype.ext (D.recover_scaled
      (fun i hi => (hS z i).mp hi) (hv z) (hv z') h1 h3)
    have hww : w = w' := Subtype.ext (D.recover_scaled
      (fun i hi => (hS w i).mp hi) (hv w) (hv w') h2 h4)
    subst z' w'
    have hcd := Units.ext (smul_left_injective K (hn z) h3)
    rw [hcd]
  have h := Fintype.card_le_of_injective enc hinj
  rw [Nat.card_eq_fintype_card]
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_units,
    Finset.card_compl, Fintype.card_fin, two_mul, pow_add, sq, mul_assoc] using h

/-- Pigeonhole the witnesses by their nonzero coordinates and output.
No infinite-field specialization or degree constant is needed. -/
theorem copyBound (he : ∀ i, D.e i ^ 2 = D.e i) (hs : ∀ i, D.e i = 0 → D.s i = 0)
    (hW : ∀ i j, D.e i = 0 → D.e j = 0 → D.W i j = 0)
    (h : ¬ ∃ z, D.Good z) :
    ∃ S : Finset (Fin k), (∃ i ∈ S, D.e i ≠ 0) ∧
      (Fintype.card K - 1) ^ (2*k + 1) ≤
        (2 ^ (k+1)) ^ 2 * Fintype.card K ^ (2 * (k - S.card)) * Nat.card (D.Copies S) := by
  classical
  have hbad (z : Fin k → Kˣ) : ¬D.Good (fun i => z i) := fun hz => h ⟨_, hz⟩
  choose v b hv using fun z => D.normalized (hbad z)
  let color : (Fin k → Kˣ) → Finset (Fin k) × Bool :=
    fun z => (Finset.univ.filter (fun i => v z i ≠ 0), b z)
  let fiber (y : Finset (Fin k) × Bool) := Finset.univ.filter (fun z => color z = y)
  obtain ⟨y, _, hy⟩ := Finset.univ.exists_max_image
    (fun y => (fiber y).card) Finset.univ_nonempty
  let Z := fiber y
  let S := y.1
  have hsize : (Fintype.card K - 1)^k ≤ 2^(k+1) * Z.card := by
    have hc : Fintype.card (Fin k → Kˣ) ≤ Fintype.card (Finset (Fin k) × Bool) * Z.card := by
      by_contra! hn
      obtain ⟨t, ht⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card color hn
      exact (hy t (Finset.mem_univ _)).not_gt ht
    simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_units, Fintype.card_finset,
      Fintype.card_fin, Fintype.card_bool, pow_succ] using hc
  have hc (z : Z) : color z = y := (Finset.mem_filter.mp z.property).2
  have hS (z : Z) (i : Fin k) : i ∈ S ↔ v z i ≠ 0 := by
    change i ∈ y.1 ↔ _
    rw [← hc z]
    simp [color]
  have ha (z : Z) : row D.e (v z) = if y.2 then D.line else 0 := by
    rw [← hc z]
    exact (hv z).2.2
  refine ⟨S, ?_, ?_⟩
  · have hZ : Z.Nonempty := by
      have hq : 1 < Fintype.card K := Fintype.one_lt_card
      apply Finset.card_pos.mp
      by_contra! hle
      rw [Nat.eq_zero_of_le_zero hle, mul_zero] at hsize
      exact (pow_pos (Nat.sub_pos_of_lt hq) k).not_ge hsize
    obtain ⟨z, hz⟩ := hZ
    obtain ⟨i, hi, hi'⟩ := D.oneType (z := z) hs hW (hv z).1 (hv z).2.1
    exact ⟨i, (hS ⟨z, hz⟩ i).mpr hi, hi'⟩
  · have hu := D.copyInjection he hs S Z (fun z => v z) _
      (fun z => (hv z).1) hS (fun z => (hv z).2.1) ha
    rw [pow_succ, pow_mul', mul_assoc]
    calc
      _ ≤ (2^(k+1) * Z.card)^2 * (Fintype.card K - 1) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsize _)
      _ = (2^(k+1))^2 * (Z.card^2 * (Fintype.card K - 1)) := by rw [mul_pow, mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ hu

#print axioms copyInjection
#print axioms copyBound

#print axioms row_smul
#print axioms satisfies_smul
#print axioms normalized
#print axioms zeroType
#print axioms oneType
#print axioms support_of_solution
#print axioms recover
#print axioms recover_scaled

end Char2Symplectic.Universal.Graph.Data

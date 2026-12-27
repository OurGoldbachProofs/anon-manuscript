import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace UniformDynamicalOrbits.IntegralSlots

variable {V : Type*}

def Separated (I : Finset ℕ) (L : ℕ) (p : ℕ → V) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i + L ≤ j → p i ≠ p j

theorem slotCount [DecidableEq V] (I : Finset ℕ) (S : Finset V)
    {L : ℕ} (hl : 0 < L) (p : ℕ → V) (hp : ∀ i ∈ I, p i ∈ S)
    (hs : Separated I L p) : I.card ≤ S.card * L := by
  let code (i : ℕ) := (p i, i % L)
  have gap : ∀ i ∈ I, ∀ j ∈ I, i < j → code i ≠ code j := by
    intro i hi j hj hij he
    have heq : i % L = j % L := congrArg Prod.snd he
    have hq : i / L < j / L := by
      by_contra! hn
      have hm := Nat.mul_le_mul_left L hn
      have hi' := Nat.div_add_mod i L
      have hj' := Nat.div_add_mod j L
      omega
    have hm := Nat.mul_le_mul_left L hq
    rw [Nat.mul_succ] at hm
    have hi' := Nat.div_add_mod i L
    have hj' := Nat.div_add_mod j L
    exact hs i hi j hj (by omega) (congrArg Prod.fst he)
  have hsub : Set.MapsTo code I ↑(S ×ˢ Finset.range L) :=
    fun i hi => Finset.mem_product.mpr ⟨hp i hi, Finset.mem_range.mpr (Nat.mod_lt _ hl)⟩
  have hin : Set.InjOn code I := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim (gap i hi j hj h he)
    · exact h
    · exact False.elim (gap j hj i hi h he.symm)
  simpa using Finset.card_le_card_of_injOn code hsub hin

theorem largePlace (S : Finset V) (w : V → ℝ) (B : ℝ)
    (total : (S.card : ℝ) * B < ∑ v ∈ S, w v) : ∃ v ∈ S, B < w v := by
  by_contra! h
  have hb := Finset.sum_le_card_nsmul S w B h
  rw [nsmul_eq_mul] at hb
  exact total.not_ge hb

theorem earlySeparation (I : Finset ℕ) (p : ℕ → V) (proximity : ℕ → V → ℝ)
    (B : ℝ) (chosen : ∀ i ∈ I, B < proximity i (p i))
    (collision : ∀ i ∈ I, ∀ j ∈ I, i < j → ∀ v, min (proximity i v) (proximity j v) ≤ B) :
    Separated I 1 p := by
  intro i hi j hj h he
  have a := chosen i hi
  rw [he] at a
  exact (lt_min a (chosen j hj)).not_ge (collision i hi j hj h (p j))

theorem joinTimes (early late : Finset ℕ) (p : ℕ → V) (L : ℕ) (hL : 0 < L)
    (he : Separated early 1 p) (hl : Separated late L p)
    (order : ∀ i ∈ early, ∀ j ∈ late, i < j)
    (disjoint : ∀ i ∈ early, ∀ j ∈ late, p i ≠ p j) :
    Separated (early ∪ late) L p := by
  intro i hi j hj h
  rcases Finset.mem_union.mp hi with ai | bi <;>
    rcases Finset.mem_union.mp hj with aj | bj
  · exact he i ai j aj (by omega)
  · exact disjoint i ai j bj
  · have := order j aj i bi
    omega
  · exact hl i bi j bj h

theorem discardWindow [DecidableEq V] (hits I : Finset ℕ) (S : Finset V)
    {L M : ℕ} (hL : 0 < L) (p : ℕ → V) (hp : ∀ i ∈ I, p i ∈ S)
    (hs : Separated I L p) (bound : (hits \ I).card ≤ M) :
    hits.card ≤ S.card * L + M := by
  have h := slotCount I S hL p hp hs
  have sub : hits ⊆ I ∪ (hits \ I) := by
    intro i hi
    by_cases hi' : i ∈ I <;> simp [hi, hi']
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add h bound))

theorem middleWindow (I : Finset ℕ) {d s : ℕ} {W T : ℝ}
    (hd : 2 ≤ d) (hW : 0 < W)
    (hlo : ∀ n ∈ I, T ≤ ((d : ℝ)^n * W))
    (hhi : ∀ n ∈ I, ((d : ℝ)^n * W) < (d : ℝ)^s * T) :
    I.card ≤ s := by
  rcases I.eq_empty_or_nonempty with h | h
  · simp [h]
  let j := I.min' h
  have hj : j ∈ I := I.min'_mem h
  have sub : I ⊆ Finset.Ico j (j+s) := by
    intro n hn
    refine Finset.mem_Ico.mpr ⟨I.min'_le n hn, ?_⟩
    by_contra! hle
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have hi := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd' hle) hW.le
    have hu := mul_le_mul_of_nonneg_left (hlo j hj) (pow_nonneg (Nat.cast_nonneg d) s)
    rw [Nat.add_comm, pow_add, mul_assoc] at hi
    exact (hhi n hn).not_ge (hu.trans hi)
  simpa using Finset.card_le_card sub

end UniformDynamicalOrbits.IntegralSlots

#print axioms UniformDynamicalOrbits.IntegralSlots.slotCount
#print axioms UniformDynamicalOrbits.IntegralSlots.largePlace
#print axioms UniformDynamicalOrbits.IntegralSlots.earlySeparation
#print axioms UniformDynamicalOrbits.IntegralSlots.joinTimes
#print axioms UniformDynamicalOrbits.IntegralSlots.discardWindow
#print axioms UniformDynamicalOrbits.IntegralSlots.middleWindow

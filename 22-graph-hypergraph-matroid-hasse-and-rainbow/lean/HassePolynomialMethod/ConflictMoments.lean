import HassePolynomialMethod.PinnedCylinders

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace HassePolynomialMethod
open Polynomial Finset

open scoped Classical
variable {I E K : Type*} [Field K] [Fintype I] [DecidableEq I]

/-- Labels may have equal supports. Each label specifies both colours. -/
def hitLabels (B : Finset E) (U V : E → Finset I) (x : I → Bool) :=
  B.filter fun e => Fits (U e) (V e) x

omit [Fintype I] in
theorem simultaneous_pins (F : Finset E) (U V : E → Finset I) (x : I → Bool) :
    Fits (F.biUnion U) (F.biUnion V) x ↔ ∀ e ∈ F, Fits (U e) (V e) x := by
  constructor
  · intro h e he i
    exact ⟨fun hi => (h i).1 (mem_biUnion.mpr ⟨e,he,hi⟩),
      fun hi => (h i).2 (mem_biUnion.mpr ⟨e,he,hi⟩)⟩
  · intro h i
    constructor
    · intro hi
      obtain ⟨e,he,hu⟩ := mem_biUnion.mp hi
      exact (h e he i).1 hu
    · intro hi
      obtain ⟨e,he,hv⟩ := mem_biUnion.mp hi
      exact (h e he i).2 hv

omit [Fintype I] in
theorem binomial_pins (B : Finset E) (U V : E → Finset I) (x : I → Bool) (k : ℕ) :
    (((hitLabels B U V x).card.choose k : ℕ) : K) =
      ∑ F ∈ B.powersetCard k, if Fits (F.biUnion U) (F.biUnion V) x then (1 : K) else 0 := by
  rw [sum_boole,← card_powersetCard]
  congr 2
  ext F
  simp only [mem_powersetCard,mem_filter,simultaneous_pins,hitLabels,subset_iff]
  aesop

def critical (K : Type*) [Field K] (d : I → ℕ) (q : ℕ) (U V : Finset I) : K :=
  if Disjoint U V ∧ freeMass d U V + 1 = q then (-1) ^ V.card else 0

def moment (K : Type*) [Field K] (B : Finset E) (U V : E → Finset I) (d : I → ℕ)
    (q b k : ℕ) : K :=
  ∑ x ∈ layer d q b, spin K x * ((hitLabels B U V x).card.choose k : K)

variable {p e q : ℕ} [Fact p.Prime] [CharP K p]

theorem moment_formula (hq : q = p ^ e) (d : I → ℕ) (hd : ∀ i, ∃ a, d i = p ^ a)
    (B : Finset E) (U V : E → Finset I) (k : ℕ)
    (bound : ∀ F ∈ B.powersetCard k, Disjoint (F.biUnion U) (F.biUnion V) →
      q ≤ freeMass d (F.biUnion U) (F.biUnion V) + 1)
    {b : ℕ} (hb : b < q) :
    moment K B U V d q b k =
      ∑ F ∈ B.powersetCard k, critical K d q (F.biUnion U) (F.biUnion V) := by
  unfold moment
  simp_rw [binomial_pins,Finset.mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro F hF
  by_cases hj : Disjoint (F.biUnion U) (F.biUnion V)
  · exact pin_sum hq d hd _ _ (bound F hF hj) hb
  · rw [critical,ite_eq_right (fun h => hj h.1)]
    apply sum_eq_zero
    intro x _
    apply ite_eq_right
    intro hx
    exact hj (Finset.disjoint_left.mpr fun i hu hV =>
      (by decide : true ≠ false) (((hx i).1 hu).symm.trans ((hx i).2 hV)))

theorem every_layer (hq : q = p ^ e) (d : I → ℕ) (hd : ∀ i, ∃ a, d i = p ^ a)
    (B : Finset E) (U V : E → Finset I) (k : ℕ)
    (bound : ∀ F ∈ B.powersetCard k, Disjoint (F.biUnion U) (F.biUnion V) →
      q ≤ freeMass d (F.biUnion U) (F.biUnion V) + 1)
    (he : (∑ F ∈ B.powersetCard k, critical K d q (F.biUnion U) (F.biUnion V)) ≠ 0)
    {b : ℕ} (hb : b < q) :
    ∃ x ∈ layer d q b, k ≤ (hitLabels B U V x).card ∧ ¬p ∣ (hitLabels B U V x).card.choose k := by
  rw [← moment_formula hq d hd B U V k bound hb] at he
  obtain ⟨x,hx,h⟩ := exists_ne_zero_of_sum_ne_zero he
  have h' := (mul_ne_zero_iff.mp h).2
  refine ⟨x,hx,?_,mt (CharP.cast_eq_zero_iff K p _).mpr h'⟩
  by_contra! lt
  exact h' (by rw [Nat.choose_eq_zero_of_lt lt,Nat.cast_zero])
end HassePolynomialMethod

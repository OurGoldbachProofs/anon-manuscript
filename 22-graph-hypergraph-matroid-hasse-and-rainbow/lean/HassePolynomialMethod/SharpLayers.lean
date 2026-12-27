import HassePolynomialMethod.MatchingSlices

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace HassePolynomialMethod
open Polynomial Finset

open scoped Classical
variable {I E K : Type*} [Field K] [Fintype I] [DecidableEq I]
variable {p e q : ℕ} [Fact p.Prime] [CharP K p]

theorem overshoot (hq : q = p ^ e) {b : ℕ} (hb : b < q) (D : ℕ) :
    slice q b ((X-1) ^ (q-1) * X ^ D : K[X]) = 1 ∧
    slice q b ((X-1) ^ q * X ^ D : K[X]) = 0 ∧
    ((X-1) ^ (q-1) * X ^ D : K[X]).natDegree = q-1+D := by
  have hm : (X-1 : K[X]).Monic := by simpa using monic_X_sub_C (1 : K)
  have hn : (X-1 : K[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : K)
  refine ⟨?_,?_,?_⟩
  · rw [edge_slice hq hb,eval_X_pow,one_pow]
  · exact (cyclic_boundary hq q (Q := (X ^ D : K[X])) (by simp)).mpr le_rfl b hb
  · rw [(hm.pow _).natDegree_mul (monic_X_pow D),hm.natDegree_pow,hn,mul_one,natDegree_X_pow]

/-- If the free weight is one below the modulus, the zero word is isolated. -/
theorem isolated_word (d : I → ℕ) (hp : ∀ i, 0 < d i) (V : Finset I)
    (he : freeMass d ∅ V + 1 = q) {x : I → Bool} (hx : x ∈ layer d q 0)
    (hf : Fits ∅ V x) : x = fun _ => false := by
  have hle : (∑ i, charge d i (x i)) ≤ freeMass d ∅ V := by
    rw [freeMass,sum_filter]
    apply sum_le_sum
    intro i _
    by_cases hi : i ∈ V
    · simp [hi,(hf i).2 hi,charge]
    · cases x i <;> simp [hi,charge]
  have ha := (mem_filter.mp hx).2
  rw [Nat.mod_eq_of_lt (show (∑ i, charge d i (x i)) < q by omega)] at ha
  funext i
  have H := single_le_sum (f := fun t => charge d t (x t))
    (fun j _ => Nat.zero_le _) (mem_univ i)
  rw [ha] at H
  cases ht : x i
  · rfl
  · simp [charge,ht,(hp i).ne'] at H

/-- Any positive number of repeated labels saturates the union bound. -/
theorem repeated_pins (hq : q = p ^ e) (d : I → ℕ) (hd : ∀ i, ∃ a, d i = p ^ a)
    (V : Finset I) (he : freeMass d ∅ V + 1 = q) (B : Finset E) (hB : B.Nonempty) :
    let U₀ : E → Finset I := fun _ => ∅
    let V₀ : E → Finset I := fun _ => V
    (∀ b < q, moment K B U₀ V₀ d q b B.card = (-1)^V.card) ∧
    (∀ x ∈ layer d q 0, x ≠ (fun _ => false) → hitLabels B U₀ V₀ x = ∅) ∧
    hitLabels B U₀ V₀ (fun _ => false) = B := by
  intro U₀ V₀
  have hU : B.biUnion U₀ = ∅ := by ext; simp [U₀]
  have hV : B.biUnion V₀ = V := by
    ext i
    obtain ⟨t,ht⟩ := hB
    exact ⟨fun hi => by obtain ⟨s,_,hs⟩ := mem_biUnion.mp hi; exact hs,
      fun hi => mem_biUnion.mpr ⟨t,ht,hi⟩⟩
  refine ⟨?_,?_,?_⟩
  · intro b hb
    have ht : B.powersetCard B.card = {B} := by
      ext F
      rw [mem_powersetCard,mem_singleton]
      exact ⟨fun h => eq_of_subset_of_card_le h.1 h.2.ge,fun h => h ▸ ⟨Subset.rfl,rfl⟩⟩
    have bound (F : Finset E) (hF : F ∈ B.powersetCard B.card) :
        q ≤ freeMass d (F.biUnion U₀) (F.biUnion V₀) + 1 := by
      rw [ht,mem_singleton] at hF
      rw [hF,hU,hV,he]
    rw [moment_formula hq d hd _ _ _ _ (fun F ht _ => bound F ht) hb,ht,sum_singleton,hU,hV]
    simp [critical,he]
  · intro x hx ne
    have hn : ¬ Fits ∅ V x := by
      intro hf
      apply ne
      apply isolated_word d _ V he hx hf
      intro i
      obtain ⟨a,ha⟩ := hd i
      rw [ha]
      exact pow_pos (Fact.out : Nat.Prime p).pos _
    simp [hitLabels,U₀,V₀,hn]
  · simp [hitLabels,U₀,V₀,Fits,accepts]

theorem layer_cost (hq : q = p ^ e) (d : I → ℕ) (hd : ∀ i, ∃ a, d i = p ^ a)
    (large : q ≤ ∑ i, d i) (B : Finset E) (U V : E → Finset I) (k r : ℕ)
    (cost : ∀ t ∈ B, mass d (U t ∪ V t) ≤ r)
    {b : ℕ} (hb : b < q) {z : I → Bool} (hz : z ∈ layer d q b) (c : K)
    (off : ∀ x ∈ layer d q b, x ≠ z → ((hitLabels B U V x).card.choose k : K) = c)
    (gap : ((hitLabels B U V z).card.choose k : K) ≠ c) :
    (∑ i, d i) + 1 ≤ k * r + q := by
  obtain ⟨F,hF,_,small⟩ := layer_cover hq d hd large B U V k hb hz c off gap
  obtain ⟨sub,hk⟩ := mem_powersetCard.mp hF
  have he : F.biUnion U ∪ F.biUnion V = F.biUnion fun i => U i ∪ V i := by
    ext i
    simp only [mem_union,mem_biUnion]
    aesop
  have h : mass d (F.biUnion U ∪ F.biUnion V) ≤ k * r := by
    rw [he]
    refine (union_cost d F _).trans ?_
    simpa only [hk,smul_eq_mul] using
      sum_le_card_nsmul F (fun t => mass d (U t ∪ V t)) r (fun t ht => cost t (sub ht))
  have := free_add d (F.biUnion U) (F.biUnion V)
  omega

/-- Groups of pins with union leaving exactly q-1 free units attain the
single-exception threshold. Equal, disjoint and overlapping groups are allowed. -/
theorem grouped_pins (d : I → ℕ) (hp : ∀ i, 0 < d i) (B : Finset E) (V : E → Finset I)
    (he : freeMass d ∅ (B.biUnion V) + 1 = q) {x : I → Bool} (hx : x ∈ layer d q 0) :
    (hitLabels B (fun _ => ∅) V x).card.choose B.card =
      if x = (fun _ => false) then 1 else 0 := by
  split
  · next h => simp [h,hitLabels,Fits,accepts]
  · next ne =>
    apply Nat.choose_eq_zero_of_lt
    apply card_lt_card
    refine ⟨filter_subset _ _,fun hs => ne (isolated_word d hp _ he hx ?_)⟩
    intro i
    refine ⟨by simp,?_⟩
    intro hi
    obtain ⟨t,ht,hv⟩ := mem_biUnion.mp hi
    exact ((mem_filter.mp (hs ht)).2 i).2 hv

end HassePolynomialMethod

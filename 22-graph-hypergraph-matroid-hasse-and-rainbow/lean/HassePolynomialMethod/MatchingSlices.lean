import HassePolynomialMethod.LayerPuncture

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

def mass (d : I → ℕ) (U : Finset I) := ∑ i ∈ U, d i

theorem free_add (d : I → ℕ) (U V : Finset I) :
    mass d (U ∪ V) + freeMass d U V = ∑ i, d i := by
  simpa only [mass,freeMass,filter_mem_eq_inter,univ_inter] using
    sum_filter_add_sum_filter_not univ (fun i => i ∈ U ∪ V) d

omit [Fintype I] in
theorem union_cost (d : I → ℕ) (F : Finset E) (U : E → Finset I) :
    mass d (F.biUnion U) ≤ ∑ t ∈ F, mass d (U t) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [mass]
  | @insert t F ht ih =>
    rw [biUnion_insert,sum_insert ht]
    have h := sum_union_inter (s₁ := U t) (s₂ := F.biUnion U) (f := d)
    unfold mass at *
    omega

/-- Maximal weight unions at the critical size count all layer moments. -/
theorem packing_identity (hq : q = p ^ e) (d : I → ℕ) (hd : ∀ i, ∃ a, d i = p ^ a)
    (B : Finset E) (U : E → Finset I) (k r : ℕ) (cost : ∀ t ∈ B, mass d (U t) ≤ r)
    (size : (∑ i, d i) + 1 = k*r + q) {b : ℕ} (hb : b < q) :
    moment K B U (fun _ => ∅) d q b k =
      ((B.powersetCard k).filter (fun F => mass d (F.biUnion U) = k*r)).card := by
  have hF (F : Finset E) (hf : F ∈ B.powersetCard k) :
      mass d (F.biUnion U) ≤ k*r := by
    obtain ⟨hs,hk⟩ := mem_powersetCard.mp hf
    refine (union_cost d F U).trans ?_
    simpa only [hk,smul_eq_mul] using
      sum_le_card_nsmul F (fun t => mass d (U t)) r (fun t ht => cost t (hs ht))
  have he (F : Finset E) : (F.biUnion fun _ => (∅ : Finset I)) = ∅ := by ext; simp
  have hf (F : Finset E) : mass d (F.biUnion U) + freeMass d (F.biUnion U) ∅ = ∑ i, d i := by
    simpa using free_add d (F.biUnion U) ∅
  have bound (F : Finset E) (ht : F ∈ B.powersetCard k) :
      q ≤ freeMass d (F.biUnion U) (F.biUnion fun _ => ∅) + 1 := by
    rw [he]
    have := hf F
    have := hF F ht
    omega
  rw [moment_formula hq d hd B U (fun _ => ∅) k (fun F ht _ => bound F ht) hb,← sum_boole]
  apply sum_congr rfl
  intro F _
  rw [critical,he]
  have eq : freeMass d (F.biUnion U) ∅ + 1 = q ↔ mass d (F.biUnion U) = k*r := by
    have := hf F
    omega
  simp [eq]

theorem packing_lift (hq : q = p ^ e) (d : I → ℕ) (hd : ∀ i, ∃ a, d i = p ^ a)
    (B : Finset E) (U : E → Finset I) (k r : ℕ) (cost : ∀ t ∈ B, mass d (U t) ≤ r)
    (size : (∑ i, d i) + 1 = k*r + q)
    (count : ¬p ∣ ((B.powersetCard k).filter (fun F => mass d (F.biUnion U) = k*r)).card)
    {b : ℕ} (hb : b < q) :
    ∃ x ∈ layer d q b, ¬p ∣ (hitLabels B U (fun _ => ∅) x).card.choose k := by
  have h := mt (CharP.cast_eq_zero_iff (ZMod p) p _).mp count
  rw [← packing_identity hq d hd B U k r cost size hb] at h
  obtain ⟨x,hx,hn⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨x,hx,mt (CharP.cast_eq_zero_iff (ZMod p) p _).mpr (mul_ne_zero_iff.mp hn).2⟩
end HassePolynomialMethod

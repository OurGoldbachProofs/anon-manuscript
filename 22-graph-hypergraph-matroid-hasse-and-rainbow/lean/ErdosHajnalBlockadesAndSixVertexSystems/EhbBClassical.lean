import ErdosHajnalBlockadesAndSixVertexSystems.EhbBProduct

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V : Type}

/-- Exact integral certificate before relaxing to an asymptotic scale. -/
theorem eh_product_raw [Fintype U] {H : SimpleGraph U} {G : SimpleGraph V}
    (hf : InducedFree H G) {S : Finset V} {k r : ℕ}
    (hr : Fintype.card U < r) (hk : 2 * 2^k ≤ r)
    (hs : r^(Fintype.card U * k) ≤ S.card) : ProductAtLeast G S (2^k) := by
  induction k generalizing S with
  | zero =>
    simp only [Nat.mul_zero, pow_zero] at hs
    rw [pow_zero]
    exact product_one G hs
  | succ k ih =>
    rw [mul_add, mul_one, add_comm, pow_add] at hs
    rw [pow_succ] at hk ⊢
    have h4 : 4 * 2^k ≤ r := by omega
    have hq : 0 < r^(Fintype.card U * k) := Nat.pow_pos (by omega)
    obtain ⟨F,hF,A,ha,B,hb,hA,hB,sp⟩ := sparse_rows_of_free hf hr hq hs
    have ih' := fun (T : Finset V) => @ih T (by omega : 2 * 2^k ≤ r)
    rcases hF with rfl | rfl
    · exact product_double ha hb hA hB sp hq (Nat.pow_pos (by decide)) h4 (fun T _ => ih' T)
    · exact product_compl.mp (product_double ha hb hA hB sp hq (Nat.pow_pos (by decide)) h4
        (fun T _ hT => product_compl.mpr (ih' T hT)))

/-- Comparing the exact scale with a square in the exponent. -/
theorem eh_threshold (h k : ℕ) :
    (2^(k+h+1))^(h*k) ≤ 2^(((h+2)*k)^2) := by
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  by_cases hz : k = 0
  · simp [hz]
  have h₁ : k+h+1 ≤ (h+2)*k := by
    have ht : h ≤ h*k := Nat.le_mul_of_pos_right _ (by omega)
    rw [add_mul]
    omega
  have h₂ : h*k ≤ (h+2)*k := Nat.mul_le_mul_right _ (by omega)
  rw [sq]
  exact Nat.mul_le_mul h₁ h₂

/-- The size of the forbidden graph enters only in the scale factor.
The conclusion holds locally on every sufficiently large subset. -/
theorem eh_product_square [Fintype U] {H : SimpleGraph U} {G : SimpleGraph V}
    (hf : InducedFree H G) {S : Finset V} {k : ℕ}
    (hs : 2^(((Fintype.card U+2)*k)^2) ≤ S.card) :
    ProductAtLeast G S (2^k) := by
  refine eh_product_raw hf ?_ ?_ ((eh_threshold _ _).trans hs)
  · exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem eh_hom_square [Fintype U] {H : SimpleGraph U} {G : SimpleGraph V}
    [Fintype V] (hf : InducedFree H G) {k : ℕ}
    (hs : 2^(((Fintype.card U+2)*k)^2) ≤ Fintype.card V) :
    2^k ≤ homNum G ^ 2 :=
  product_to_hom (eh_product_square (S := Finset.univ) hf (by rwa [Finset.card_univ]))

end Ehb

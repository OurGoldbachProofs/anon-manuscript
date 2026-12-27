import AlonTarsiAndRotaBasisSystems.AtrBridge
import AlonTarsiAndRotaBasisSystems.AtrGlynnSieve

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Atr

variable {I : Type*}

def Latin (σ : I → Equiv.Perm I) : Prop :=
  ∀ i, Function.Bijective (fun j => σ j i)

theorem inverse_latin [Fintype I] {σ : I → Equiv.Perm I} (h : Latin σ) : Latin σ⁻¹ := by
  intro i
  refine Finite.injective_iff_bijective.mp fun a b hab => ?_
  apply (h (σ⁻¹ a i)).1
  change σ a (σ⁻¹ a i) = σ b (σ⁻¹ a i)
  conv => rhs; rw [hab]
  simp

variable [DecidableEq I] [Fintype I]

noncomputable def polarity (σ : I → Equiv.Perm I) : ℤˣ :=
  ∏ j, Equiv.Perm.sign (σ j)

noncomputable def symbolSum (I : Type*) [DecidableEq I] [Fintype I] : ℤ := by
  classical
  exact ∑ σ : I → Equiv.Perm I, if Latin σ then (polarity σ : ℤ) else 0

theorem polarity_val (σ : I → Equiv.Perm I) :
    (polarity σ : ℤ) = ∏ j, (Equiv.Perm.sign (σ j) : ℤ) :=
  map_prod (Units.coeHom ℤ) _ _

theorem symbol_eq (n : ℕ) : symbolSum (Fin n) = Glynn.coefficient n := by
  classical
  simp only [symbolSum, Latin, polarity_val, Glynn.coefficient]

theorem diagonal_sign (I : Type*) [Fintype I] [DecidableEq I] :
    Equiv.Perm.sign (Equiv.prodComm I I) =
      (-1) ^ (Fintype.card I * (Fintype.card I - 1) / 2) := by
  let s : Equiv.Perm (I × I) := Equiv.prodComm I I
  have h : s ^ 2 = 1 := by rw [sq]; rfl
  let e : Function.fixedPoints s ≃ I :=
    { toFun := fun x => x.val.1
      invFun := fun i => ⟨(i,i), rfl⟩
      left_inv := by
        rintro ⟨⟨i,j⟩, hij⟩
        change (j,i) = (i,j) at hij
        have hji : i = j := congrArg Prod.snd hij
        exact Subtype.ext (Prod.ext rfl hji)
      right_inv := fun _ => rfl }
  rw [Equiv.Perm.sign_of_pow_two_eq_one h, Fintype.card_congr e,
    Fintype.card_prod, Nat.mul_sub_one]

/-- The three coordinate projections of a Latin square give two factorizations
of the same permutation of the grid. -/
theorem grid_sign (σ τ υ : I → Equiv.Perm I)
    (ht : ∀ i j, τ i j = σ j i) (hu : ∀ i j, υ i j = σ⁻¹ j i) :
    polarity σ * polarity τ = Equiv.Perm.sign (Equiv.prodComm I I) * polarity υ := by
  have he : (Equiv.prodCongrLeft τ : Equiv.Perm (I × I)) =
      (Equiv.prodComm I I : Equiv.Perm (I × I)) *
      (Equiv.prodCongrLeft υ : Equiv.Perm (I × I)) * Equiv.prodCongrRight σ := by
    ext ⟨j,i⟩ <;> simp [Equiv.Perm.mul_apply, ht, hu]
  have hs := congrArg Equiv.Perm.sign he
  rw [map_mul, map_mul, Equiv.Perm.sign_prodCongrLeft,
    Equiv.Perm.sign_prodCongrLeft, Equiv.Perm.sign_prodCongrRight] at hs
  unfold polarity
  rw [hs, mul_left_comm, Int.units_mul_self, mul_one]

noncomputable def transposeLatin (σ : {s : I → Equiv.Perm I // Latin s}) :
    {s : I → Equiv.Perm I // Latin s} :=
  ⟨fun i => Equiv.ofBijective _ (σ.property i), fun j => (σ.val j).bijective⟩

noncomputable def invertLatin (σ : {s : I → Equiv.Perm I // Latin s}) :
    {s : I → Equiv.Perm I // Latin s} :=
  ⟨σ.val⁻¹, inverse_latin σ.property⟩

noncomputable def cycleLatin (I : Type*) [DecidableEq I] [Fintype I] :
    Equiv.Perm {s : I → Equiv.Perm I // Latin s} where
  toFun σ := transposeLatin (invertLatin σ)
  invFun σ := invertLatin (transposeLatin σ)
  left_inv σ := by
    have ht : ∀ s : {s : I → Equiv.Perm I // Latin s},
        transposeLatin (transposeLatin s) = s := fun s => Subtype.ext (funext fun _ => Equiv.ext fun _ => rfl)
    dsimp only
    rw [ht]
    exact Subtype.ext (inv_inv σ.val)
  right_inv σ := by
    have ht : ∀ s : {s : I → Equiv.Perm I // Latin s},
        invertLatin (invertLatin s) = s := fun s => Subtype.ext (inv_inv s.val)
    dsimp only
    rw [ht]
    exact Subtype.ext (funext fun _ => Equiv.ext fun _ => rfl)

theorem weight_zero {σ : I → Equiv.Perm I} (h : ¬Latin σ) : weight σ = 0 := by
  unfold Latin at h
  push Not at h
  obtain ⟨i, hi⟩ := h
  rw [weight, Finset.prod_eq_zero (f := fun i => eps (fun j => σ j i)) (Finset.mem_univ i) (eps_zero hi), mul_zero]

theorem janssen_term (σ : {s : I → Equiv.Perm I // Latin s}) :
    weight σ.val = (Equiv.Perm.sign (Equiv.prodComm I I) : ℤ) *
      (polarity (cycleLatin I σ).val : ℤ) := by
  let τ := (transposeLatin σ).val
  have hs := grid_sign σ.val τ (cycleLatin I σ).val (fun _ _ => rfl) (fun _ _ => rfl)
  have he (i : I) : eps (fun j => σ.val j i) = (Equiv.Perm.sign (τ i) : ℤ) :=
    eps_perm (τ i)
  rw [weight, ← polarity_val]
  simp_rw [he]
  rw [← polarity_val, ← Units.val_mul, hs, Units.val_mul]

theorem symbol_subtype [Fintype {s : I → Equiv.Perm I // Latin s}] :
    symbolSum I = ∑ σ : {s : I → Equiv.Perm I // Latin s}, (polarity σ.val : ℤ) := by
  classical
  rw [symbolSum, ← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

theorem janssen (I : Type*) [DecidableEq I] [Fintype I] :
    imbalance I = (-1) ^ (Fintype.card I * (Fintype.card I - 1) / 2) * symbolSum I := by
  classical
  have h : imbalance I = ∑ σ : {s : I → Equiv.Perm I // Latin s}, weight σ.val := by
    rw [imbalance, ← Finset.sum_subtype (Finset.univ.filter Latin) (by simp) weight]
    exact (Finset.sum_subset (Finset.filter_subset _ _) fun s hs h =>
      weight_zero (fun hl => h (Finset.mem_filter.mpr ⟨hs,hl⟩))).symm
  rw [h, symbol_subtype, Finset.mul_sum]
  refine Fintype.sum_equiv (cycleLatin I) _ _ fun σ => ?_
  rw [janssen_term, diagonal_sign]
  simp

end Atr

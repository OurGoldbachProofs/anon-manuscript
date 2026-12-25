import AlgebraicLifting.Core.F64Torus
import AlgebraicLifting.Core.F64Spectrum

/-! # Characters on the solution set of the cubic substitution -/

noncomputable section
namespace AlgebraicLifting.Core.F64
open scoped Classical

def labels : Label ≃ ZMod 3 × ZMod 3 := Equiv.prodCongr (ZMod.finEquiv 3) (ZMod.finEquiv 3)

def residue (x : Point) := labels (label x)

theorem residue_surjective : Function.Surjective residue := by
  intro a
  obtain ⟨⟨j,k⟩,rfl⟩ := labels.surjective a
  exact ⟨encode j k (false,false),congrArg labels (encode_label _ _ _)⟩

theorem tag_mul (i j : Fin 3) : tag (i+j) = tag i * tag j := by
  rw [tag,tag,tag, ← pow_add,Fin.val_add]
  exact pow_eq_pow_of_modEq (Nat.mod_modEq _ 3) primω.pow_eq_one

theorem residue_mul (x y : Point) : residue (x*y) = residue x + residue y := by
  obtain ⟨j,k,h⟩ : ∃ j k, label x = (j,k) := ⟨_,_,rfl⟩
  obtain ⟨u,v,h'⟩ : ∃ u v, label y = (u,v) := ⟨_,_,rfl⟩
  have e : label (x*y) = (j+u,k+v) := by
    obtain ⟨a,b⟩ := (label_iff _ _ _).mp h
    obtain ⟨c,d⟩ := (label_iff _ _ _).mp h'
    simp [label_iff, mul_pow,a,b,c,d,tag_mul]
  rw [residue, residue, residue, h,h',e]
  rfl

theorem residue_kernel (x : Point) : residue x = 0 ↔ ∃ y : Point, pullPower cubic y = x := by
  have hz : residue x = 0 ↔ label x = (0,0) := by
    change labels (label x) = labels (0,0) ↔ _
    exact labels.injective.eq_iff
  have hc (y : Point) (i : Fin 2) : pullPower cubic y i = y i ^ 3 := by
    simp [pullPower, cubic]
  rw [hz, label_iff, show tag 0 = 1 by rfl]
  constructor
  · intro h
    have prim : IsPrimitiveRoot (g^3) 21 := primitive.pow (by decide) (by decide : 63 = 3 * 21)
    have hh (i : Fin 2) : ∃ z : Kˣ, z ^ 3 = x i := by
      have hh' : (x i : K) ^ 21 = 1 := by fin_cases i; exact h.1; exact h.2
      obtain ⟨j,_,hj⟩ := prim.eq_pow_of_pow_eq_one hh'
      refine ⟨Units.mk0 (g^j) (pow_ne_zero _ gn), Units.ext ?_⟩
      rw [Units.val_pow_eq_pow_val]
      exact (pow_right_comm g j 3).trans hj
    choose y hy using hh
    exact ⟨y,funext fun i => (hc y i).trans (hy i)⟩
  · rintro ⟨y,rfl⟩
    have hh (i : Fin 2) : (pullPower cubic y i : K)^21 = 1 := by
      rw [hc, Units.val_pow_eq_pow_val, ← pow_mul, show 3*21 = Fintype.card K - 1 by rw [card]]
      exact FiniteField.pow_card_sub_one_eq_one _ (y i).ne_zero
    exact ⟨hh _,hh _⟩

theorem solution_coeff (c : Bool) (χ : AddChar (ZMod 3 × ZMod 3) ℂ) :
    Spectrum.coeff (load c) χ = ∑ s : Solutions c, χ (residue s.val) := by
  have h : load c = Spectrum.load (fun s : Solutions c => residue s.val) := by
    funext a
    let e : fiber c (labels.symm a) ≃ {s : Solutions c // residue s.val = a} :=
      Equiv.subtypeEquivRight (p := fun s : Solutions c => label s.val = labels.symm a)
        (q := fun s => residue s.val = a) fun _ => labels.eq_symm_apply
    let _ : DecidableEq (ZMod 3 × ZMod 3) := fun _ _ => Classical.propDecidable _
    unfold load Spectrum.load
    exact (Nat.card_eq_fintype_card.symm.trans (Nat.card_congr e)).trans
      Nat.card_eq_fintype_card
  rw [h,Spectrum.load_coeff]

theorem sharp_sum (χ : AddChar (ZMod 3 × ZMod 3) ℂ) (h : χ ≠ 0) :
    ‖∑ s : Solutions true, χ (residue s.val)‖ = 4 := by
  rw [← solution_coeff,sharp_character χ h]

theorem sharp_sum_energy :
    ∑ χ ∈ Finset.univ.erase (0 : AddChar (ZMod 3 × ZMod 3) ℂ),
      ‖∑ s : Solutions true, χ (residue s.val)‖ ^ 2 = 128 := by
  simp_rw [← solution_coeff]
  exact sharp_energy.1

end AlgebraicLifting.Core.F64

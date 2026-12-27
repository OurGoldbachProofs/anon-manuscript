import KugaSatakeCliffordLifting.KscNormalizer
import KugaSatakeCliffordLifting.KscTrialityLift

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace KugaSatakeCliffordLifting

open CliffordAlgebra
variable {K : Type*} [Field K] [CharZero K] {d : K}

theorem tripleOnto (hd : d ≠ 0) : Function.Surjective (fun g : spinGroup (octForm d) => spinTriple g) := by
  intro t
  obtain ⟨E⟩ := diagonalOct hd
  let g : spinGroup (octForm d) := ⟨(spinLift hd t.val).val,spinCriterion E _ (liftNorm hd t)
    (fun v => ⟨t.val.1 v,(liftNormalizes hd t v).symm⟩)⟩
  refine ⟨g,?_⟩
  have e : onBlocks d (spinEven g) = (t.val.2.1.toLinearMap, t.val.2.2.toLinearMap) :=
    (halfSpinIsomorphism hd).apply_symm_apply _
  apply Subtype.ext
  apply Prod.ext
  · apply LinearEquiv.ext
    intro v
    change rho (octForm d) g v = t.val.1 v
    apply faithful (octForm d)
    apply (spinGroup.toUnits g).isUnit.mul_right_cancel
    change ι _ (rho (octForm d) g v) * g.val = ι _ (t.val.1 v) * g.val
    have hu : (g⁻¹).val*g.val = 1 := (spinGroup.toUnits g).inv_val
    rw [rhoConj, mul_assoc _ (g⁻¹).val,hu,mul_one]
    exact (liftNormalizes hd t v).symm
  · apply Prod.ext
    · apply LinearEquiv.ext
      intro v
      exact DFunLike.congr_fun (congrArg Prod.fst e) v
    · apply LinearEquiv.ext
      intro v
      exact DFunLike.congr_fun (congrArg Prod.snd e) v

def tripleEquiv (hd : d ≠ 0) : spinGroup (octForm d) ≃* related d where
  toEquiv := Equiv.ofBijective (fun g : spinGroup (octForm d) => spinTriple g) ⟨fun {g h} => spinFaithful hd g h,tripleOnto hd⟩
  map_mul' g h := by
    apply Subtype.ext
    apply Prod.ext
    · apply LinearEquiv.ext
      intro x
      change rho (octForm d) (g*h) x = rho (octForm d) g (rho (octForm d) h x)
      rw [map_mul,mul_apply_eq_comp]
    · have e : onBlocks d (spinEven (g*h)) = onBlocks d (spinEven g)*onBlocks d (spinEven h) :=
        map_mul (blockHom d) (spinEven g) (spinEven h)
      apply Prod.ext
      · apply LinearEquiv.ext
        intro v
        exact DFunLike.congr_fun (congrArg Prod.fst e) v
      · apply LinearEquiv.ext
        intro v
        exact DFunLike.congr_fun (congrArg Prod.snd e) v

def spinTriality (hd : d ≠ 0) : MulAut (spinGroup (octForm d)) :=
  ((tripleEquiv hd).trans (triality d)).trans (tripleEquiv hd).symm

theorem transported (hd : d ≠ 0) (g : spinGroup (octForm d)) :
    tripleEquiv hd (spinTriality hd g) = triality d (tripleEquiv hd g) := by
  simp [spinTriality]

theorem spinOuter (hd : d ≠ 0) :
    ¬∃ g : spinGroup (octForm d), ∀ h, spinTriality hd h = g * h * g⁻¹ := by
  rintro ⟨g,hg⟩
  apply trialityOuter d
  refine ⟨tripleEquiv hd g,?_⟩
  intro t
  obtain ⟨h,rfl⟩ := (tripleEquiv hd).surjective t
  rw [← transported,hg,map_mul,map_mul,map_inv]

theorem spinOrder (hd : d ≠ 0) : orderOf (spinTriality hd) = 3 := by
  have hc : spinTriality hd ^ 3 = 1 := by
    apply MulEquiv.ext
    intro x
    apply (tripleEquiv hd).injective
    change tripleEquiv hd (spinTriality hd (spinTriality hd (spinTriality hd x))) = tripleEquiv hd x
    rw [transported,transported,transported]
    rfl
  apply orderOf_eq_prime hc
  intro e
  apply spinOuter hd
  exact ⟨1,fun h => by simp [e]⟩

end KugaSatakeCliffordLifting

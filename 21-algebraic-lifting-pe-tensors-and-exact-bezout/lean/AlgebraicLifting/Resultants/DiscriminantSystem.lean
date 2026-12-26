import AlgebraicLifting.Resultants.DiscriminantIndependent

/-! # A polynomial resultant criterion for any finite family of ternary forms -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Resultants

open MvPolynomial

variable {I K E : Type} [Fintype I] [Field K] [Field E] [Algebra K E]
  {d : ℕ} {f : I → Form K}

/-- Each row has its own independent variables. -/
def genericCombinations {R : Type} [CommRing R] (f : I → Form R) (i : Fin 3) :
    Form (MvPolynomial (Fin 3 × I) R) :=
  ∑ j, C (X (i,j)) * MvPolynomial.map C (f j)

/-- The parameter polynomial tests simultaneous vanishing of an
overdetermined family of forms of the same positive degree. -/
def systemResultant {R : Type} [CommRing R] (d : ℕ) (hd : 0 < d) (f : I → Form R) :
    MvPolynomial (Fin 3 × I) R :=
  macaulayRes (fun _ => d) (fun _ => hd) (genericCombinations f)

theorem combinations_homogeneous (hf : ∀ j, (f j).IsHomogeneous d) (i : Fin 3) :
    (genericCombinations f i).IsHomogeneous d := by
  apply IsHomogeneous.sum
  intro j _
  exact ((hf j).map C).C_mul _

theorem eval_combination (f : I → Form K) (c : Fin 3 × I → E) (x : Fin 3 → E) (i : Fin 3) :
    eval x (MvPolynomial.map (aeval c).toRingHom (genericCombinations f i)) =
      ∑ j, c (i,j) * aeval x (f j) := by
  have hc : ((aeval (R := K) c).toRingHom).comp C = algebraMap K E :=
    RingHom.ext (fun a => aeval_C c a)
  have he (j) : (aeval (R := K) c).toRingHom (X j) = c j := aeval_X c j
  simp only [genericCombinations, map_sum, map_mul, map_C, MvPolynomial.map_map,
    hc, eval_C, he]
  simp only [eval_map, aeval_def]

theorem systemResultant_of_root (hd : 0 < d) (hf : ∀ j, (f j).IsHomogeneous d)
    {x : Fin 3 → K} (hx : x ≠ 0) (hz : ∀ i, eval x (f i) = 0) :
    systemResultant d hd f = 0 := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hx
  let y := (x k)⁻¹ • x
  have hy (i) : eval y (f i) = 0 := by
    unfold y
    rw [(hf i).eval_smul, hz, mul_zero]
  apply chart_zero (d := fun _ => d) (fun _ => hd) (combinations_homogeneous hf)
    (x := C ∘ y) (k := k)
  · intro i
    rw [genericCombinations, map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_mul, ← map_eval, hy, map_zero, mul_zero]
  change (C ((x k)⁻¹ * x k) : MvPolynomial (Fin 3 × I) K) = 1
  rw [inv_mul_cancel₀ hk, map_one]

theorem recover_generic_root (hd : 0 < d) (hf : ∀ j, (f j).IsHomogeneous d)
    (h : systemResultant d hd f = 0) (c : Fin 3 × I → E) (hc : AlgebraicIndependent K c)
    [IsAlgClosed E] :
    ∃ (y : Fin 3 → E) (k : Fin 3), y k = 1 ∧ ∀ j, aeval y (f j) = 0 := by
  let φ := (aeval (R := K) c).toRingHom
  let g i := MvPolynomial.map φ (genericCombinations f i)
  have hg (i) : (g i).IsHomogeneous d := (combinations_homogeneous hf i).map φ
  have h₀ := congrArg φ h
  rw [systemResultant,map_macaulayRes,map_zero] at h₀
  obtain ⟨z,hz,hg'⟩ := (macaulay_iff (d := fun _ => d) (fun _ => hd) hg).mp h₀
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hz
  let y := (z k)⁻¹ • z
  have hy : y k = 1 := inv_mul_cancel₀ hk
  refine ⟨y,k,hy,recover_all_forms f c hc hy ?_⟩
  intro i
  rw [← eval_combination]
  change eval ((z k)⁻¹ • z) (g i) = 0
  rw [(hg i).eval_smul,hg',mul_zero]

/-- A projective root over the algebraically closed field exists exactly
when all coefficients of the parameter resultant vanish. -/
theorem systemResultant_iff [IsAlgClosed K] (hd : 0 < d) (hf : ∀ j, (f j).IsHomogeneous d) :
    systemResultant d hd f = 0 ↔ ∃ x : Fin 3 → K, x ≠ 0 ∧ ∀ j, eval x (f j) = 0 := by
  constructor
  · intro h
    obtain ⟨L,hL,aL,c,hc,_⟩ := Core.genericFamily K (Fin 3 × I)
    let E := AlgebraicClosure L
    let φ := IsScalarTower.toAlgHom K L E
    obtain ⟨y,k,hk,hy⟩ := recover_generic_root hd hf h (φ ∘ c)
      (hc.map' (f := φ) φ.injective)
    exact descend_normalized hk hy
  rintro ⟨x,hx,hz⟩
  exact systemResultant_of_root hd hf hx hz

end AlgebraicLifting.Resultants

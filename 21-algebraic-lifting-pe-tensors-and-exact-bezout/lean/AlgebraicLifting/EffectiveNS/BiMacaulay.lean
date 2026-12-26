import AlgebraicLifting.EffectiveNS.BiResultant

/-! The critical two-graded Macaulay map and divisibility of its maximal minors. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.EffectiveNS.Biprojective

open MvPolynomial Finset MixedVolume Projective ProjectiveEq

open Matrix

variable {d : Degrees} {R : Type} [CommRing R]

def width (d : Degrees) (j : Fin 2) := ∑ i, d i j

/-- Coefficient rectangle of bidegree (Σ aᵢ − 1, Σ bᵢ − 1). -/
abbrev Rows (d : Degrees) := Fin (width d 0) × Fin (width d 1)

/-- Multipliers of row i have bidegree (Σ aⱼ − 1 − aᵢ, Σ bⱼ − 1 − bᵢ). -/
abbrev Cols (d : Degrees) :=
  Σ i, Fin (width d 0 - d i 0) × Fin (width d 1 - d i 1)

theorem width_le (d : Degrees) (i : Fin 3) (j : Fin 2) : d i j ≤ width d j :=
  single_le_sum (f := fun k => d k j) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem dimensions (d : Degrees) :
    Fintype.card (Cols d) = Fintype.card (Rows d) + ∑ i, d i 0 * d i 1 := by
  rw [Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  simp only [Fintype.card_prod,Fintype.card_fin]
  zify
  simp only [Nat.cast_sub (width_le _ _ _)]
  simp only [width,Fin.sum_univ_three,Nat.cast_add]
  ring

def place (k : Cols d) (e : Slot d k.1) : Rows d :=
  (⟨k.2.1.val + e.1.val,by have := k.2.1.isLt; have := e.1.isLt; omega⟩,
    ⟨k.2.2.val + e.2.val,by have := k.2.2.isLt; have := e.2.isLt; omega⟩)

def macaulay (c : Index d → R) : Matrix (Rows d) (Cols d) R :=
  Matrix.of fun r k => ∑ e, if place k e = r then c ⟨k.1,e⟩ else 0

theorem map_macaulay {S : Type} [CommRing S] (φ : R →+* S) (c : Index d → R) :
    (macaulay c).map φ = macaulay (φ ∘ c) := by
  ext r k
  simp only [macaulay,Matrix.map_apply,of_apply,map_sum,Function.comp_apply]
  refine sum_congr rfl fun e _ => ?_
  split <;> simp

def weights (d : Degrees) (x : Coord → R) (r : Rows d) : R :=
  x (.inr 0) ^ r.1.val * x (.inr 1) ^ r.2.val

theorem column_eval (x : Coord → R) (hx : ∀ j, x (.inl j) = 1)
    (c : Index d → R) (k : Cols d) :
    (weights d x ᵥ* macaulay c) k =
      (x (.inr 0) ^ k.2.1.val * x (.inr 1) ^ k.2.2.val) * value c k.1 x := by
  rw [vecMul,dotProduct,value,mul_sum]
  simp only [macaulay,of_apply,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [Fintype.sum_eq_single (place k e)]
  · simp [weights,place,term,hx,pow_add]
    ring
  intro r hr
  rw [ite_eq_right (Ne.symm hr),mul_zero]

/-- Every maximal minor of the critical Macaulay map is an integral multiple
of the intrinsic resultant. -/
theorem resultant_dvd_minor (hd : Meets d) (e : Rows d ↪ Cols d) :
    resultant d hd ∣ ((macaulay (X : Index d → CoeffRing d)).submatrix id e).det := by
  apply (resultant_dvd hd _).mp
  rw [RingHom.map_det_submatrix,map_macaulay]
  have he : incidence d ∘ X = generic d := funext fun i => eval₂Hom_X' _ _ i
  rw [he]
  by_contra h
  have hz : weights d (chart d) ᵥ* (macaulay (generic d)).submatrix id e = 0 := by
    funext r
    change (weights d (chart d) ᵥ* macaulay (generic d)) (e r) = 0
    rw [column_eval _ (fun _ => rfl),generic_zero,mul_zero]
  have hn := Matrix.eq_zero_of_vecMul_eq_zero h hz
  have hp : 0 < width d 0 ∧ 0 < width d 1 := by
    unfold width
    unfold Meets at hd
    simp only [Fin.sum_univ_three]
    by_cases ha : d 0 0 = 0
    · simp [ha] at hd
      omega
    by_cases hb : d 1 1 = 0
    · simp [hb] at hd
      omega
    omega
  have hu := congrFun hn (⟨0,hp.1⟩,⟨0,hp.2⟩)
  simp [weights] at hu

end AlgebraicLifting.EffectiveNS.Biprojective

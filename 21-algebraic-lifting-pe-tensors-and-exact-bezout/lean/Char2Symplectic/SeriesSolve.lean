import Char2Symplectic.Regularize
import Char2Symplectic.Universal.HenselLift

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Laurent
open Matrix PowerSeries Universal.Frequency
variable {I K J : Type} [Fintype I] [DecidableEq I] [Field K]

/-- Clear one simple pole in the row operations. The right hand side
has residue in the image even when the residue matrix is singular. -/
theorem integralSolve (U L H : Matrix I I K) (h0 : H * U = 0)
    (h1 : (U + H * L).det ≠ 0) (b : I → K) (hb : H *ᵥ b = 0)
    (A : Matrix I I (PowerSeries K)) (B : I → PowerSeries K)
    (hA : ∀ i j, X^2 ∣ A i j - C (U i j) - X * C (L i j))
    (hB : ∀ i, X ∣ B i - C (b i)) :
    A.det ≠ 0 ∧ ∃ v, A *ᵥ v = B := by
  choose E he using hA
  choose e he' using hB
  let D := C.mapMatrix L + (X : PowerSeries K) • Matrix.of E
  have eq : A = C.mapMatrix U + (X : PowerSeries K) • D := by
    apply Matrix.ext
    intro i j
    change A i j = C (U i j) + X * (C (L i j) + X * E i j)
    rw [sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp (he i j))]
    ring
  have eq' : B = C ∘ b + (X : PowerSeries K) • e := by
    funext i
    exact (sub_eq_iff_eq_add.mp (he' i)).trans (add_comm _ _)
  let R := (X : PowerSeries K) • (1 : Matrix I I (PowerSeries K)) + C.mapMatrix H
  let T := A + C.mapMatrix H * D
  have mul : R * A = (X : PowerSeries K) • T := by
    unfold R T
    rw [add_mul,Matrix.smul_mul,Matrix.one_mul,smul_add]
    congr 1
    rw [eq,mul_add,← map_mul,h0,map_zero,zero_add,Matrix.mul_smul]
  have val : constantCoeff.mapMatrix T = U + H * L := by
    rw [show T = _ from rfl,map_add,map_mul,eq,map_add]
    have red (V : Matrix I I K) : constantCoeff.mapMatrix (C.mapMatrix V) = V := by
      ext; simp
    rw [red, red, show constantCoeff.mapMatrix ((X : PowerSeries K) • D) = 0 from by ext; simp,
      add_zero,show constantCoeff.mapMatrix D = L from by ext; simp [D]]
  have ht : IsUnit T.det := by
    rw [isUnit_iff_constantCoeff,RingHom.map_det,val]
    exact isUnit_iff_ne_zero.mpr h1
  have nd : R.det * A.det ≠ 0 := by
    rw [← det_mul,mul,det_smul]
    exact mul_ne_zero (pow_ne_zero _ X_ne_zero) ht.ne_zero
  refine ⟨right_ne_zero_of_mul nd,?_⟩
  have rhs : R *ᵥ B = (X : PowerSeries K) • (B + C.mapMatrix H *ᵥ e) := by
    have hz : C.mapMatrix H *ᵥ (C ∘ b) = 0 := by
      funext i
      change (H.map C *ᵥ (C ∘ b)) i = 0
      rw [← RingHom.map_mulVec,hb,Pi.zero_apply,map_zero]
    rw [show R = _ from rfl,add_mulVec,smul_mulVec,one_mulVec,smul_add]
    congr 1
    rw [eq',mulVec_add,hz,zero_add,mulVec_smul]
  refine ⟨T⁻¹ *ᵥ (B + C.mapMatrix H *ᵥ e), ?_⟩
  apply mulVec_injective_of_det_ne_zero (left_ne_zero_of_mul nd)
  rw [mulVec_mulVec _ R A,mul,smul_mulVec,mulVec_mulVec,mul_nonsing_inv _ ht,one_mulVec,rhs]

omit [DecidableEq I] in
theorem compareValues {S : Type} [CommRing S]
    (A B : Matrix I I S) (v w a b : I → S) (hv : A *ᵥ v = a)
    (hw : B *ᵥ w = b) (hs : Aᵀ = A) (t : S)
    (hA : ∀ i j, t ∣ A i j - B i j) (ha : ∀ i, t ∣ a i - b i) :
    t ∣ v ⬝ᵥ a - w ⬝ᵥ b := by
  have h : w ⬝ᵥ a = v ⬝ᵥ A *ᵥ w := by
    rw [dotProduct_mulVec,← mulVec_transpose,hs,hv,dotProduct_comm]
  have e : v ⬝ᵥ a - w ⬝ᵥ b =
      v ⬝ᵥ (a-b) + w ⬝ᵥ (a-b) - v ⬝ᵥ (A-B) *ᵥ w := by
    rw [dotProduct_sub,dotProduct_sub,sub_mulVec,dotProduct_sub,hw,h]
    ring
  rw [e]
  have d (u : I → S) : t ∣ u ⬝ᵥ (a - b) :=
    Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (ha i) _
  refine dvd_sub (dvd_add (d v) (d w)) (Finset.dvd_sum fun i _ => ?_)
  exact dvd_mul_of_dvd_right (Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (hA i j) _) _

theorem contract (x : J → K)
    (f : {y : J → PowerSeries K // ∀ i, constantCoeff (y i) = x i} →
      {y : J → PowerSeries K // ∀ i, constantCoeff (y i) = x i})
    (hc : ∀ n : ℕ, ∀ y z, (∀ i, X^(n+1) ∣ y.val i - z.val i) →
      ∀ i, X^(n+1+1) ∣ (f y).val i - (f z).val i) :
    ∃ y, f y = y := by
  let T := {y : J → PowerSeries K // ∀ i, constantCoeff (y i) = x i}
  let Y : ℕ → T := Nat.rec (motive := fun _ => T)
    ⟨C ∘ x,fun i => constantCoeff_C _⟩ (fun _ y => f y)
  have coh (n : ℕ) (i : J) : X^(n+1) ∣ (Y (n+1)).val i - (Y n).val i := by
    induction n generalizing i with
    | zero => rw [pow_one,X_dvd_iff,map_sub,(Y (0+1)).property,(Y 0).property,sub_self]
    | succ n ih => exact hc n (Y (n+1)) (Y n) ih i
  obtain ⟨u,hu⟩ := series_completion (fun n => (Y n).val) coh
  have hr (i : J) : constantCoeff (u i) = x i := by
    have h := hu 0 i
    rwa [pow_one,X_dvd_iff,map_sub,(Y 0).property,sub_eq_zero] at h
  let y : T := ⟨u,hr⟩
  refine ⟨y,Subtype.ext (funext fun i => sub_eq_zero.mp ?_)⟩
  apply PowerSeries.ext
  intro n
  rw [map_zero]
  refine X_pow_dvd_iff.mp ?_ n (Nat.lt_succ_of_lt (Nat.lt_succ_self n))
  have a := hc n y (Y n) (hu n) i
  have b := hu (n+1) i
  have h := dvd_sub a b
  rwa [show f (Y n) = Y (n+1) from rfl,sub_sub_sub_cancel_right] at h

end Char2Symplectic.Laurent

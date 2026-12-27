module

public import FunctionFieldBSDBrauerSiegel.ArithmeticTransfer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section
namespace FunctionFieldBSDBrauerSiegel

open Finset

variable {d : ℕ} {S : Spectrum d}

/-- Restrict to a sublattice of index dividing tau on the first argument. -/
structure ClearingRows {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (tau : ℕ) where
  rows : Matrix (Fin n) (Fin n) ℤ
  integral : Matrix (Fin n) (Fin n) ℤ
  index : 0 < rows.det
  small : rows.det ≤ tau
  clearRows : (Int.castRingHom ℝ).mapMatrix rows * G =
    (Int.castRingHom ℝ).mapMatrix integral

theorem minorFloor {n tau : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (h : 0 < G.det) (c : ClearingRows G tau) : 1 ≤ (tau : ℝ) * G.det := by
  have e := congrArg Matrix.det c.clearRows
  rw [Matrix.det_mul, ← RingHom.map_det, ← RingHom.map_det] at e
  change (c.rows.det : ℝ) * G.det = (c.integral.det : ℝ) at e
  have hp : 0 < (c.rows.det : ℝ) := by exact_mod_cast c.index
  have hi : 0 < c.integral.det := by
    exact_mod_cast (show (0 : ℝ) < c.integral.det by rw [← e]; positivity)
  have h1 : (1 : ℝ) ≤ c.integral.det := by exact_mod_cast (show 1 ≤ c.integral.det by omega)
  rw [← e] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast c.small) h.le)

/-- Squared projected minima, with the cube version of Minkowski in each projection. -/
structure ReducedFrame {G : Type*} [AddCommGroup G] (A : BSDData S)
    (height : G → ℝ) (torsion : Set G) (I : ℝ) where
  b : Fin A.rank → G
  generate : AddSubgroup.closure (torsion ∪ Set.range b) = ⊤
  square : Fin A.rank → ℝ
  positive : ∀ i, 0 < square i
  gram : ∀ i : Fin A.rank, Matrix (Fin i.val) (Fin i.val) ℝ
  determinant : ∀ i, 0 < (gram i).det
  clearing : ∀ i, ClearingRows (gram i) A.tau
  minkowski : ∀ i, (square i)^(A.rank-i.val) * (gram i).det ≤
    ((A.rank-i.val : ℕ) : ℝ)^(A.rank-i.val) * (I*A.R)
  reduced : ∀ i, height (b i) ≤ square i + (∑ j ∈ univ.filter (· < i), square j) / 4

theorem projectedEstimate {k : ℕ} (hk : 0 < k) {s D V J T : ℝ}
    (hs : 0 < s) (ht : 0 ≤ T) (hd : 1 ≤ T*D)
    (hv : 1 ≤ V) (hj : J*T ≤ V) (hm : s^k*D ≤ (k : ℝ)^k*J) :
    s ≤ k*V := by
  apply le_of_pow_le_pow_left₀ hk.ne' (by positivity)
  rw [mul_pow]
  calc
    _ ≤ s^k*(T*D) := le_mul_of_one_le_right (by positivity) hd
    _ = s^k*D*T := by ring
    _ ≤ (k : ℝ)^k*J*T := mul_le_mul_of_nonneg_right hm ht
    _ = (k : ℝ)^k*(J*T) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hj.trans (le_self_pow₀ hv hk.ne')) (by positivity)

variable {G : Type*} [AddCommGroup G] {A : BSDData S} {height : G → ℝ}
    {torsion : Set G} {I V : ℝ}

theorem projectedHeight (F : ReducedFrame A height torsion I)
    (hV : 1 ≤ V) (hI : I*A.R*A.tau ≤ V) (i : Fin A.rank) :
    F.square i ≤ A.rank*V := by
  have h := projectedEstimate (Nat.sub_pos_of_lt i.isLt) (F.positive i)
    (Nat.cast_nonneg A.tau) (minorFloor (F.determinant i) (F.clearing i))
    hV hI (F.minkowski i)
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _))
    (zero_le_one.trans hV))

def basisCap (r : ℕ) (V : ℝ) : ℝ := (1+(r : ℝ)/4)*r*V

theorem integralBasisHeight (F : ReducedFrame A height torsion I)
    (hV : 1 ≤ V) (hI : I*A.R*A.tau ≤ V) (i : Fin A.rank) :
    height (F.b i) ≤ basisCap A.rank V := by
  have h := projectedHeight F hV hI
  have n : (univ.filter (· < i)).card ≤ A.rank := by
    simpa using card_filter_le (univ : Finset (Fin A.rank)) (· < i)
  have bound := sum_le_card_nsmul (univ.filter (· < i)) F.square (A.rank * V)
    (fun j _ => h j)
  rw [nsmul_eq_mul] at bound
  have hsum := bound.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr n)
    (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hV)))
  unfold basisCap
  linarith only [F.reduced i, h i, hsum]

theorem basisVolume (A : BSDData S) {I J U : ℝ}
    (hi : 0 ≤ I) (hj : I ≤ J) (hu : special S ≤ U) :
    I*A.R*A.tau ≤ J*(arithmeticScale A * U) := by
  have h : A.R*A.tau ≤ arithmeticScale A * U := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hu (scalePositive A).le)
    change A.R * A.tau ≤ A.H * A.T * A.U / A.D * special S
    rw [← A.leading, mul_assoc]
    have ht := A.hR
    exact le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast (show 1 ≤ A.sha from A.hsha))
  rw [mul_assoc]
  have hr := A.hR
  exact mul_le_mul hj h (by positivity) (hi.trans hj)

/-- A finite Northcott enumeration which covers the cutoff generates, including torsion. -/
theorem northcottCertificate (F : ReducedFrame A height torsion I)
    (ht : ∀ P ∈ torsion, height P = 0)
    (hV : 1 ≤ V) (hI : I*A.R*A.tau ≤ V) (naive : G → ℝ) (c : ℝ)
    (cmp : ∀ P, naive P ≤ height P + c) (search : Finset G)
    (complete : ∀ P, naive P ≤ basisCap A.rank V + c → P ∈ search) :
    AddSubgroup.closure (search : Set G) = ⊤ := by
  apply top_unique
  rw [← F.generate]
  apply AddSubgroup.closure_mono
  rintro P (hp | ⟨i, rfl⟩)
  · apply complete
    have : 0 ≤ V := zero_le_one.trans hV
    exact (cmp _).trans (add_le_add_left
      ((ht P hp).le.trans (by unfold basisCap; positivity)) _)
  · exact complete _ ((cmp _).trans (add_le_add_left (integralBasisHeight F hV hI i) _))

/-- A separately certified squared height gap also gives a regulator bound. -/
theorem gapRefinement (A : BSDData S) {gap I : ℝ}
    (minkowski : gap^A.rank ≤ (A.rank : ℝ)^A.rank * (I*A.R)) :
    A.sha * gap^A.rank * A.tau ≤ (A.rank : ℝ)^A.rank * I *
      (arithmeticScale A * special S) := by
  have h : arithmeticScale A * special S = A.sha * A.R * A.tau := A.leading.symm
  rw [h]
  calc
    _ ≤ (A.sha : ℝ) * ((A.rank : ℝ)^A.rank * (I*A.R)) * A.tau := by gcongr
    _ = _ := by ring

#print axioms minorFloor
#print axioms projectedEstimate
#print axioms projectedHeight
#print axioms integralBasisHeight
#print axioms basisVolume
#print axioms northcottCertificate
#print axioms gapRefinement

end FunctionFieldBSDBrauerSiegel

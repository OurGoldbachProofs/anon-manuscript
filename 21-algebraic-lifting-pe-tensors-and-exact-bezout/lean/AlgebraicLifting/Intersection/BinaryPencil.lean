import AlgebraicLifting.Intersection.MultiplicityBKK
import AlgebraicLifting.MixedVolume.LocalSharp
import AlgebraicLifting.MixedVolume.BlockExamples
import AlgebraicLifting.CharTwo.Binary

/-! # A singular sharp example from binary matrix pencils -/
noncomputable section
namespace AlgebraicLifting.Intersection.BinaryPencil
open AlgebraicLifting.CharTwo.Transfer MixedVolume MvPolynomial

/-- Each row is the determinant of a one by one binary transfer pencil. -/
def system (i : Fin 2) : MvPolynomial (Fin 2) Bit :=
  (poly (0 : Matrix (Fin 1) (Fin 1) Bit)
    (fun j : Fin 2 => if j = i then 1 else 0)).det

theorem system_eq (i : Fin 2) : system i = X i ^ 2 := by
  rw [system, Matrix.det_fin_one, poly, Matrix.add_apply, Matrix.sum_apply,
    Finset.sum_eq_single i]
  · simp [liftB, ← add_assoc, _root_.CharTwo.add_self_eq_zero]
  · intro j _ hji
    simp [liftB, hji]
  · simp

def segments (i : Fin 2) : MixedVolume.Poly (Fin 2) :=
  ⟨{0, Pi.single i 2}, by simp⟩

theorem support (i : Fin 2) : system i ∈ MixedVolume.slice Bit (segments i).body := by
  rw [system_eq, X_pow_eq_monomial, MixedVolume.mem_slice]
  intro e he
  obtain rfl := Finset.mem_singleton.mp (support_monomial_subset he)
  apply hull_mem
  rw [show (⇑(Finsupp.single i 2 : Fin 2 →₀ ℕ)) = Pi.single i 2 by
    ext; simp [Pi.single_apply,Finsupp.single_apply,eq_comm]]
  simp [segments]

theorem volume : mixedVolume (fun i => (segments i).body) = 4 := by
  unfold segments MixedVolume.Poly.body
  rw [mixedVolume_segments (fun i => Pi.single i 2)]
  norm_num [Matrix.det_fin_two, Pi.single_apply]

theorem binary_bound (Z : Finset (Fin 2 → Bit)) (h : ∀ x ∈ Z, IsIsolatedZero system x) :
    ∑ x ∈ Z, MixedVolume.multiplicity system x ≤ 4 := by
  have h0 (i) : 0 ∈ (segments i).body := by
    rw [← show embed (0 : Fin 2 → ℕ) = 0 by ext; simp [embed]]
    exact hull_mem (Finset.mem_insert_self _ _)
  have hb := affineMultiplicityBKK segments system support h0 Z h
  rw [volume] at hb
  exact_mod_cast hb

theorem binary_sharp :
    IsIsolatedZero system 0 ∧
    (Matrix.of fun i j => eval 0 (pderiv j (system i))).det = 0 ∧
    MixedVolume.multiplicity system 0 = 4 ∧
    (MixedVolume.multiplicity system 0 : ℝ) = mixedVolume (fun i => (segments i).body) := by
  have he : system = fun i => (X i : MvPolynomial (Fin 2) Bit)^2 := funext system_eq
  have hm : MixedVolume.multiplicity system 0 = 4 := by
    rw [he, diagonal_multiplicity (fun _ => 2) (by simp)]
    norm_num
  refine ⟨?_,?_,hm,by rw [hm,volume]; norm_num⟩
  · rw [he]
    exact isolated_of_primary (diagonal_radical (fun _ => 2) (by simp))
  · rw [Matrix.det_fin_two]
    simp [system_eq,pderiv_X]

end AlgebraicLifting.Intersection.BinaryPencil

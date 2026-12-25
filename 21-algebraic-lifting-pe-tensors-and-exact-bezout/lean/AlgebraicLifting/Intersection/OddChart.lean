import AlgebraicLifting.Intersection.MultiplicityBKK
import AlgebraicLifting.Intersection.FaceSimple
import AlgebraicLifting.MixedVolume.BlockChain
import AlgebraicLifting.OddTensor.Cramer

/-! # A cubic Cramer chart with mixed volume one -/
noncomputable section
namespace AlgebraicLifting.Intersection.OddChart
open MvPolynomial MixedVolume OddTensor

def region (j : Fin 2) : MixedVolume.Poly (Fin 2) :=
  ⟨if j = 0 then {0, Pi.single 0 1} else {0, Pi.single 0 3, Pi.single 1 1}, by
    split <;> simp⟩

theorem volume : mixedVolume (fun j => (region j).body) = 1 := by
  apply mixedVolume_triangular (fun j => (region j).verts) (fun _ => 0)
  intro j
  fin_cases j <;> decide +kernel

variable (K : Type) [Field K]

def columns (j : Fin 2) (_ : Fin 1) : MvPolynomial (Fin 2) K :=
  if j = 0 then 1 else X 0

def system := equationsP 3 1 (columns K) 1

theorem first : system K 0 = X 0 + 1 := by
  simp [system,equationsP,columns,Matrix.cramer_one]

theorem second : system K 1 = X 1 + X 0 ^ 3 := by
  simp [system,equationsP,columns,Matrix.cramer_one]

theorem degree_product : ∏ i, (system K i).totalDegree = 3 := by
  rw [Fin.prod_univ_two,first,second,
    totalDegree_add_eq_left_of_totalDegree_lt (by simp),
    totalDegree_add_eq_right_of_totalDegree_lt (by simp)]
  simp

theorem basis_power (i : Fin 2) (d : ℕ) :
    atom K (Pi.single i d) = (X i : MvPolynomial (Fin 2) K)^d := by
  rw [X_pow_eq_monomial, atom, Core.term]
  congr 1
  ext j
  simp [eq_comm]

theorem support (j : Fin 2) : system K j ∈ MixedVolume.slice K (region j).body := by
  have hp (i : Fin 2) (d : ℕ) (h : Pi.single i d ∈ (region j).verts) :
      (X i : MvPolynomial (Fin 2) K)^d ∈ MixedVolume.slice K (region j).body := by
    rw [← basis_power]
    exact atom_mem _ (hull_mem h)
  have h1 (i : Fin 2) (h : Pi.single i 1 ∈ (region j).verts) :
      (X i : MvPolynomial (Fin 2) K) ∈ MixedVolume.slice K (region j).body := by
    simpa using hp i 1 h
  rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
  · rw [first]
    exact Submodule.add_mem _ (h1 0 (by decide))
      (by simpa using hp 0 0 (by decide))
  rw [second]
  exact Submodule.add_mem _ (h1 1 (by decide)) (hp 0 3 (by decide))

theorem bound (Z : Finset (Fin 2 → K)) (h : ∀ x ∈ Z, IsIsolatedZero (system K) x) :
    ∑ x ∈ Z, multiplicity (system K) x ≤ 1 := by
  have h0 (j) : 0 ∈ (region j).body := by
    rw [← show embed (0 : Fin 2 → ℕ) = 0 by ext; simp [embed]]
    apply hull_mem
    fin_cases j <;> decide
  have hb := affineMultiplicityBKK region _ (support K) h0 Z h
  rw [volume] at hb
  exact_mod_cast hb

theorem sharp [CharP K 3] :
    IsIsolatedZero (system K) ![-1,1] ∧ MixedVolume.multiplicity (system K) ![-1,1] = 1 := by
  apply simple_isolated_multiplicity
  · intro i
    fin_cases i <;> norm_num [first,second]
  rw [system, jacobian 3 (dvd_refl 3)]
  simp

end AlgebraicLifting.Intersection.OddChart

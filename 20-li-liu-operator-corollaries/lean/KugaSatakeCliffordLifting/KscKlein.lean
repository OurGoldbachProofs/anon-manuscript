import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace KugaSatakeCliffordLifting

open exteriorPower
variable {K : Type*} [Field K]

def low : Fin 6 → Fin 4 := ![0,0,0,1,1,2]
def high : Fin 6 → Fin 4 := ![1,2,3,2,3,3]

def plucker (K : Type*) [Field K] : (Fin 4 → K) [⋀^Fin 2]→ₗ[K] (Fin 6 → K) where
  toFun v i := v 0 (low i) * v 1 (high i) - v 0 (high i) * v 1 (low i)
  map_update_add' v i a b := by
    funext j
    fin_cases i <;> simp <;> ring
  map_update_smul' v i c a := by
    funext j
    fin_cases i <;> simp <;> ring
  map_eq_zero_of_eq' v i j h ne := by
    have e : v 0 = v 1 := by
      fin_cases i <;> fin_cases j <;> simp_all
    funext k
    simp only [e, Pi.zero_apply,mul_comm,sub_self]

def pluckerMap (K : Type*) [Field K] : (⋀[K]^2 (Fin 4 → K)) →ₗ[K] (Fin 6 → K) :=
  alternatingMapLinearEquiv (plucker K)

theorem pluckerValue (v : Fin 2 → Fin 4 → K) (i : Fin 6) :
    pluckerMap K (ιMulti K 2 v) i = v 0 (low i) * v 1 (high i) - v 0 (high i) * v 1 (low i) := by
  rw [pluckerMap,alternatingMapLinearEquiv_apply_ιMulti]
  rfl

set_option maxHeartbeats 600000 in
theorem pluckerSurjective (K : Type*) [Field K] : Function.Surjective (pluckerMap K) := by
  have e (i : Fin 6) : Pi.basisFun K (Fin 6) i ∈ LinearMap.range (pluckerMap K) := by
    refine ⟨ιMulti K 2 ![Pi.basisFun K (Fin 4) (low i),Pi.basisFun K (Fin 4) (high i)],?_⟩
    funext j
    rw [pluckerValue]
    fin_cases i <;> fin_cases j <;> norm_num [Pi.basisFun_apply,Pi.single_apply,low,high]
  intro x
  change x ∈ LinearMap.range (pluckerMap K)
  rw [← (Pi.basisFun K (Fin 6)).sum_repr x]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (e i)

def kleinEquiv (K : Type*) [Field K] : (⋀[K]^2 (Fin 4 → K)) ≃ₗ[K] (Fin 6 → K) :=
  LinearEquiv.ofBijective (pluckerMap K) ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [exteriorPower.finrank_eq]; decide) (f := pluckerMap K)).mpr (pluckerSurjective K),
    pluckerSurjective K⟩

def klein (K : Type*) [Field K] : QuadraticForm K (Fin 6 → K) :=
  QuadraticMap.linMulLin (LinearMap.proj 0) (LinearMap.proj 5) -
  QuadraticMap.linMulLin (LinearMap.proj 1) (LinearMap.proj 4) +
  QuadraticMap.linMulLin (LinearMap.proj 2) (LinearMap.proj 3)

theorem pluckerRelation (v : Fin 2 → Fin 4 → K) : klein K (kleinEquiv K (ιMulti K 2 v)) = 0 := by
  change klein K (pluckerMap K (ιMulti K 2 v)) = 0
  simp [klein,pluckerValue,low,high]
  ring

set_option maxHeartbeats 1300000 in
theorem kleinCone (w : Fin 6 → K) (h : klein K w = 0) :
    ∃ v : Fin 2 → Fin 4 → K, pluckerMap K (ιMulti K 2 v) = w := by
  change w 0*w 5-w 1*w 4+w 2*w 3 = 0 at h
  by_cases u0 : w 0 ≠ 0
  · refine ⟨![![1,0,(-w 3)/w 0,(-w 4)/w 0],![0,w 0,w 1,w 2]],?_⟩
    funext k
    rw [pluckerValue]
    fin_cases k <;> simp [low,high] <;> field_simp
    linear_combination -h
  by_cases u1 : w 1 ≠ 0
  · refine ⟨![![1,(w 3)/w 1,0,(-w 5)/w 1],![0,w 0,w 1,w 2]],?_⟩
    funext k
    rw [pluckerValue]
    fin_cases k <;> simp [low,high] <;> field_simp
    linear_combination h
  by_cases u2 : w 2 ≠ 0
  · refine ⟨![![1,(w 4)/w 2,(w 5)/w 2,0],![0,w 0,w 1,w 2]],?_⟩
    funext k
    rw [pluckerValue]
    fin_cases k <;> simp [low,high] <;> field_simp
    linear_combination -h
  by_cases u3 : w 3 ≠ 0
  · refine ⟨![![(w 1)/w 3,1,0,(-w 5)/w 3],![-w 0,0,w 3,w 4]],?_⟩
    funext k
    rw [pluckerValue]
    fin_cases k <;> simp [low,high] <;> field_simp
    linear_combination -h
  by_cases u4 : w 4 ≠ 0
  · refine ⟨![![(w 2)/w 4,1,(w 5)/w 4,0],![-w 0,0,w 3,w 4]],?_⟩
    funext k
    rw [pluckerValue]
    fin_cases k <;> simp [low,high] <;> field_simp
    linear_combination h
  by_cases u5 : w 5 ≠ 0
  · refine ⟨![![(w 2)/w 5,(w 4)/w 5,1,0],![-w 1,-w 3,0,w 5]],?_⟩
    funext k
    rw [pluckerValue]
    fin_cases k <;> simp [low,high] <;> field_simp
    linear_combination -h
  refine ⟨0,?_⟩
  funext i
  rw [pluckerValue]
  fin_cases i <;> simp_all

end KugaSatakeCliffordLifting

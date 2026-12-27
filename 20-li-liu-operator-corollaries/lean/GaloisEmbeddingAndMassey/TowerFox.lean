import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GaloisEmbeddingAndMassey.Tower
noncomputable section

variable {K A : Type} [Field K] [Ring A] [Algebra K A] {d r : ℕ}

/-- The last-letter map. -/
def tailMap (x : Fin d → A) : (Fin d → A) →ₗ[K] A where
  toFun u := ∑ i, u i * x i
  map_add' u v := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a u := by simp [Finset.smul_sum]

/-- Each row is the coefficient vector of a relation, each entry starts in degree one. -/
def coeff (P : Fin r → Fin d → Fin d → FreeAlgebra K (Fin d)) (j : Fin r) :
    Fin d → FreeAlgebra K (Fin d) := fun i => tailMap (K := K) (FreeAlgebra.ι K) (P j i)

def rel (P : Fin r → Fin d → Fin d → FreeAlgebra K (Fin d)) (j : Fin r) :
    FreeAlgebra K (Fin d) := tailMap (K := K) (FreeAlgebra.ι K) (coeff P j)

variable (π : FreeAlgebra K (Fin d) →ₐ[K] A)
variable (P : Fin r → Fin d → Fin d → FreeAlgebra K (Fin d))

/-- A quotient of a free associative algebra with precisely the indicated ideal of relations. -/
structure Presentation : Prop where
  onto : Function.Surjective π
  killed : ∀ j, π (rel P j) = 0
  generate : ∀ f, π f = 0 → f ∈ Submodule.span K
    {u | ∃ (a b : FreeAlgebra K (Fin d)) (j : Fin r), a * rel P j * b = u}

def letter (j : Fin d) : Module.End K ((Fin d → A) × K) where
  toFun z := (fun i => π (FreeAlgebra.ι K j) * z.1 i + if i = j then z.2 • (1 : A) else 0, 0)
  map_add' u v := by
    ext i
    · by_cases h : i = j <;> simp [h, mul_add, add_smul]; abel
    · simp
  map_smul' a u := by
    ext i
    · by_cases h : i = j <;> simp [h, smul_add, mul_smul]
    · simp

/-- Simultaneous right Fox derivatives, packaged as the last column of an action. -/
def action := FreeAlgebra.lift K (letter π)

def fox : FreeAlgebra K (Fin d) →ₗ[K] (Fin d → A) where
  toFun f := (action π f (0, 1)).1
  map_add' a b := by simp
  map_smul' t a := by simp

theorem action_zero (f : FreeAlgebra K (Fin d)) (v : Fin d → A) :
    action π f (v, 0) = (fun i => π f * v i, 0) := by
  induction f using FreeAlgebra.induction K (Fin d) generalizing v with
  | grade0 a => simp [Algebra.algebraMap_eq_smul_one, Pi.smul_def]
  | grade1 j => simp [action, letter]
  | mul a b ha hb => simp [ha, hb, mul_assoc]
  | add a b ha hb => simp [ha, hb, add_mul, Pi.add_def]

theorem action_split (f : FreeAlgebra K (Fin d)) (z : (Fin d → A) × K) :
    action π f z = (fun i => π f * z.1 i, 0) + z.2 • action π f (0, 1) := by
  rw [← action_zero, ← map_smul, ← map_add]
  simp

theorem action_tail (u : Fin d → FreeAlgebra K (Fin d)) :
    action π (tailMap (K := K) (FreeAlgebra.ι K) u) (0, 1) =
      (fun i => π (u i), 0) := by
  have e (j : Fin d) : action π (FreeAlgebra.ι K j) (0, 1) =
      (fun i => if i = j then (1 : A) else 0, 0) := by simp [action, letter]
  change action π (∑ j, u j * FreeAlgebra.ι K j) (0, 1) = _
  rw [map_sum, LinearMap.sum_apply]
  simp only [map_mul, mul_apply_eq_comp, e, action_zero]
  ext i
  · simp [Prod.fst_sum, Finset.sum_apply, mul_ite]
  · simp [Prod.snd_sum]

def jacobian : (Fin r → A) →ₗ[K] (Fin d → A) where
  toFun v i := ∑ j, v j * π (coeff P j i)
  map_add' u v := by ext; simp [add_mul, Finset.sum_add_distrib]
  map_smul' a v := by ext; simp [Finset.smul_sum]

theorem fox_relation (h : Presentation π P) (a b : FreeAlgebra K (Fin d)) (j : Fin r) :
    fox π (a * rel P j * b) ∈ LinearMap.range (jacobian π P) := by
  let t := (action π b (0, 1)).2
  refine ⟨fun l => if l = j then π a * (t • (1 : A)) else 0, ?_⟩
  have e : action π (rel P j) (action π b (0, 1)) =
      (fun i => t • π (coeff P j i), 0) := by
    rw [action_split, h.killed]
    simp [rel, action_tail, t, Pi.smul_def]
    rfl
  change _ = (action π (a * rel P j * b) (0, 1)).1
  rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, e, action_zero]
  ext i
  simp [jacobian, ite_mul]

theorem fox_mem (h : Presentation π P) (f : FreeAlgebra K (Fin d)) (hf : π f = 0) :
    fox π f ∈ LinearMap.range (jacobian π P) := by
  have mem := h.generate f hf
  clear hf
  induction mem using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a,b,j,rfl⟩ := hu
    exact fox_relation π P h a b j
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul t a _ ha => rw [map_smul]; exact Submodule.smul_mem _ t ha

theorem fox_exact (h : Presentation π P) :
    LinearMap.ker (tailMap (K := K) (π ∘ FreeAlgebra.ι K)) ≤
      LinearMap.range (jacobian π P) := by
  intro v hv
  choose u hu using fun i => h.onto (v i)
  have hz : π (tailMap (K := K) (FreeAlgebra.ι K) u) = 0 := by
    change π (∑ i, u i * FreeAlgebra.ι K i) = 0
    simp only [map_sum, map_mul, hu]
    exact hv
  have he := fox_mem π P h _ hz
  change (action π _ (0,1)).1 ∈ _ at he
  simpa only [action_tail, hu] using he

end
end GaloisEmbeddingAndMassey.Tower

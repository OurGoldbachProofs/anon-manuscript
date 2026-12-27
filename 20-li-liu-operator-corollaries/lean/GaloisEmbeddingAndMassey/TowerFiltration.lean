import GaloisEmbeddingAndMassey.TowerFox

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GaloisEmbeddingAndMassey.Tower
noncomputable section

open Module

variable {K A : Type} [Field K] [Ring A] [Algebra K A] {d r : ℕ}

def rows (d : ℕ) (S : Submodule K A) : Submodule K (Fin d → A) where
  carrier := {v | ∀ i, v i ∈ S}
  add_mem' h g i := S.add_mem (h i) (g i)
  smul_mem' a _ h i := S.smul_mem a (h i)
  zero_mem' _ := S.zero_mem

theorem rank_rows [FiniteDimensional K A] (S : Submodule K A) :
    finrank K (rows d S) = d * finrank K S := by
  let e : (rows d S) ≃ₗ[K] (Fin d → S) :=
    { toFun := fun v i => ⟨v.val i, v.property i⟩
      invFun := fun u => ⟨fun i => (u i).val, fun i => (u i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq]
  simp [Module.finrank_pi_fintype]

variable (π : FreeAlgebra K (Fin d) →ₐ[K] A)
variable (P : Fin r → Fin d → Fin d → FreeAlgebra K (Fin d))

/-- Products of at least n letters with arbitrary left coefficients. -/
def filtration : ℕ → Submodule K A
  | 0 => ⊤
  | n + 1 => (rows d (filtration n)).map (tailMap (K := K) (π ∘ FreeAlgebra.ι K))

theorem filtration_step (n : ℕ) : filtration π (n + 1) ≤ filtration π n := by
  induction n with
  | zero => simp [filtration]
  | succ n ih =>
    change (rows d (filtration π (n+1))).map _ ≤ (rows d (filtration π n)).map _ 
    exact Submodule.map_mono (fun v hv i => ih (hv i))

theorem append_letter (n : ℕ) {a : A} (ha : a ∈ filtration π n) (i : Fin d) :
    a * π (FreeAlgebra.ι K i) ∈ filtration π (n+1) := by
  rw [filtration]
  refine ⟨Pi.single i a, ?_, ?_⟩
  · intro j
    by_cases hj : j = i
    · simpa [hj] using ha
    · simp [hj]
  · simp [tailMap, Pi.single_apply, ite_mul]

theorem append_word (n : ℕ) (f : FreeAlgebra K (Fin d)) {a : A} (ha : a ∈ filtration π n) :
    a * π f ∈ filtration π n := by
  induction f using FreeAlgebra.induction K (Fin d) generalizing a with
  | grade0 t => simpa [Algebra.algebraMap_eq_smul_one] using (filtration π n).smul_mem t ha
  | grade1 j => exact filtration_step π n (append_letter π n ha j)
  | mul f g hf hg => rw [map_mul, ← mul_assoc]; exact hg (hf ha)
  | add f g hf hg => rw [map_add, mul_add]; exact Submodule.add_mem _ (hf ha) (hg ha)

theorem jacobian_step (n : ℕ) :
    (rows r (filtration π n)).map (jacobian π P) ≤ rows d (filtration π (n+1)) := by
  rintro _ ⟨v,hv,rfl⟩ i
  change ∑ j, v j * π (∑ k, P j i k * FreeAlgebra.ι K k) ∈ filtration π (n+1)
  simp only [map_sum, Finset.mul_sum, map_mul, ← mul_assoc]
  exact Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun k _ =>
    append_letter π n (append_word π n _ (hv j)) k

section
variable {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module K U] [Module K V] [Module K W] [FiniteDimensional K V] [FiniteDimensional K U]

/-- Truncation of an exact pair of maps. Excess generators of the kernel only help. -/
theorem truncated (f : U →ₗ[K] V) (g : V →ₗ[K] W) (h : g.ker ≤ f.range)
    (R : Submodule K U) (S : Submodule K V) (hr : R.map f ≤ S) :
    finrank K (S.map g) + finrank K g.ker + finrank K R ≤ finrank K S + finrank K U := by
  obtain ⟨T,hT⟩ := R.exists_isCompl
  have hk : S ⊔ g.ker ≤ S ⊔ T.map f := by
    refine sup_le le_sup_left ?_
    intro x hx
    obtain ⟨y,rfl⟩ := h hx
    have hy : y ∈ R ⊔ T := hT.sup_eq_top.symm ▸ (Submodule.mem_top : y ∈ (⊤ : Submodule K U))
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hy
    exact Submodule.mem_sup.mpr ⟨f u,hr ⟨u,hu,rfl⟩,f v,⟨v,hv,rfl⟩,(map_add _ _ _).symm⟩
  have e := LinearMap.finrank_range_add_finrank_ker (g.comp S.subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp,
    ← S.finrank_map_subtype_eq, Submodule.map_comap_eq, Submodule.range_subtype] at e
  have h₁ := Submodule.finrank_mono hk
  have h₂ := S.finrank_sup_add_finrank_inf_eq g.ker
  have h₃ := S.finrank_sup_add_finrank_inf_eq (T.map f)
  have h₄ := Submodule.finrank_map_le f T
  have h₅ := Submodule.finrank_add_eq_of_isCompl hT
  omega

end

variable [FiniteDimensional K A]

/-- Cumulative Hilbert function. -/
def hilbert (n : ℕ) : ℚ := (finrank K A : ℚ) - finrank K (filtration π n)

omit [FiniteDimensional K A] in
theorem range_tail :
    LinearMap.range (tailMap (K := K) (π ∘ FreeAlgebra.ι K)) = filtration π 1 := by
  have e : rows d (⊤ : Submodule K A) = ⊤ := by exact top_unique fun _ _ _ => Submodule.mem_top
  rw [filtration, filtration, e, Submodule.map_top]

theorem hilbert_step (h : Presentation π P) (n : ℕ) :
    hilbert π 1 + (d : ℚ) * hilbert π (n+1) ≤
    hilbert π (n+2) + (r : ℚ) * hilbert π n := by
  let g := tailMap (K := K) (π ∘ FreeAlgebra.ι K)
  have a := truncated _ _ (fox_exact π P h) _ _ (jacobian_step π P n)
  have b := g.finrank_range_add_finrank_ker
  change finrank K (filtration π (n+2)) + finrank K g.ker + _ ≤ _ at a
  rw [rank_rows, rank_rows, Module.finrank_pi_fintype] at a
  rw [show LinearMap.range g = filtration π 1 from range_tail π, Module.finrank_pi_fintype] at b
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at a b
  unfold hilbert
  have aq : (finrank K (filtration π (n+2)) : ℚ) + finrank K g.ker +
      r * (finrank K (filtration π n) : ℚ) ≤
      d * (finrank K (filtration π (n+1)) : ℚ) + r * (finrank K A : ℚ) := by exact_mod_cast a
  have bq : (finrank K (filtration π 1) : ℚ) + finrank K g.ker =
      d * (finrank K A : ℚ) := by exact_mod_cast b
  linarith only [aq,bq]

end
end GaloisEmbeddingAndMassey.Tower

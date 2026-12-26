import NonSplitAllGenusTwist.FamilyCertificate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NonSplitAllGenusTwist.Family
open Module LinearMap

def triple (x : Fin 3 → F) : Six := ![x 0,0,x 1,x 2,0,0]

theorem triple_seed (x : Fin 3 → F) : seed (triple x) := ⟨_,_,_,rfl⟩

theorem triple_inj : Function.Injective triple := by
  intro x y h
  funext i
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 2
  · exact congrFun h 3

variable {g : ℕ}

def assemble (g : ℕ) : (Fin g → Fin 3 → F) →ₗ[F] (Fin g → Six) where
  toFun x i := triple (x i)
  map_add' := by intro x y; ext i j; fin_cases j <;> simp [triple]
  map_smul' := by intro t x; ext i j; fin_cases j <;> simp [triple]

theorem dimension (g : ℕ) : finrank F (range (assemble g)) = 3*g := by
  have h : Function.Injective (assemble g) := by
    intro a b he
    exact funext fun i => triple_inj (congrFun he i)
  rw [LinearMap.finrank_range_of_inj h]
  simp [Module.finrank_pi_fintype, mul_comm]

/-- Columns for the four local test abscissas. The common term is allowed
to depend on the block, but it is the same for all four tests. -/
def probes (j : Fin 4) : Six :=
  ![![1,0,1,0,0,0], ![1,0,0,1,0,0], ![1,0,1,1,0,0], ![0,0,1,1,0,0]] j

theorem generate (L : Submodule F (Fin g → Six)) (i : Fin g)
    (o : Fin g → Six) (h : ∀ j, o + Pi.single i (probes j) ∈ L)
    (x : Fin 3 → F) : Pi.single i (triple x) ∈ L := by
  have d (j : Fin 4) : Pi.single i (probes j - probes 2) ∈ L := by
    have hs := L.sub_mem (h j) (h 2)
    rwa [add_sub_add_left_eq_sub,← Pi.single_sub] at hs
  have he : triple x = x 0 • (probes 3 - probes 2) + x 1 • (probes 1 - probes 2) +
      x 2 • (probes 0 - probes 2) := by
    ext k
    have neg (z : F) : -z = z := CharTwo.neg_eq _
    fin_cases k <;> simp [triple,probes,neg,sub_eq_add_neg, CharTwo.add_self_eq_zero]
  rw [he,Pi.single_add,Pi.single_add,Pi.single_smul',Pi.single_smul',Pi.single_smul']
  exact L.add_mem (L.add_mem (L.smul_mem _ (d 3)) (L.smul_mem _ (d 1))) (L.smul_mem _ (d 0))

theorem local_image (L : Submodule F (Fin g → Six)) (hd : finrank F L = 3*g)
    (points : ∀ i : Fin g, ∃ o : Fin g → Six, ∀ j, o + Pi.single i (probes j) ∈ L) :
    L = range (assemble g) := by
  symm
  apply Submodule.eq_of_le_of_finrank_le _ (by rw [dimension,hd])
  rintro _ ⟨x,rfl⟩
  have h (i : Fin g) : Pi.single i (triple (x i)) ∈ L := by
    obtain ⟨o,ho⟩ := points i
    exact generate L i o ho (x i)
  have hs := L.sum_mem (t := Finset.univ) (fun i _ => h i)
  have he : (∑ i, Pi.single i (triple (x i))) = assemble g x := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply,assemble]
  rwa [he] at hs

end NonSplitAllGenusTwist.Family

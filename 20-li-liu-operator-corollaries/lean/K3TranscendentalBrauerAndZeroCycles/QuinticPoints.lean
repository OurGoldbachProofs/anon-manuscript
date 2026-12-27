import K3TranscendentalBrauerAndZeroCycles.ResidueFields
import K3TranscendentalBrauerAndZeroCycles.QuinticJacobian

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace K3TranscendentalBrauerAndZeroCycles
namespace Quintic

open Polynomial

theorem factor_cert {n : ℕ} (hn : 2 ≤ n) (hu : n ≤ 3) :
    Irreducible ((X : ℚ[X])^n + (X+1)) ∧
      ((X : ℚ[X])^n + (X+1)).natDegree = n := by
  have deg {K : Type} [CommRing K] [Nontrivial K] :
      ((X : K[X])^n+(X+1)).natDegree = n := by
    have he : (X+1 : K[X]).natDegree = 1 := by
      simp
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [he,natDegree_X_pow]; omega),
      natDegree_X_pow]
  refine ⟨?_,deg⟩
  have hm {K : Type} [CommRing K] [Nontrivial K] : ((X : K[X])^n+(X+1)).Monic := by
    apply monic_X_pow_add
    have h : (X+1 : K[X]).degree = 1 := by
      simpa using (degree_X_pow_add_C (R := K) (n := 1) (by decide) (1 : K))
    rw [h]
    exact_mod_cast (show 1 < n by omega)
  have hi : Irreducible ((X : (ZMod 2)[X])^n+(X+1)) := by
    rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [deg]; exact hn)
      (by rw [deg]; exact hu),roots_eq_zero_iff_not_isRoot hm.ne_zero]
    simp only [IsRoot,eval_add,eval_pow,eval_X,eval_one]
    have h : n = 2 ∨ n = 3 := by omega
    rcases h with rfl | rfl <;> decide +kernel
  have hz := Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) _
    (hm (K := ℤ)) (by simpa using hi)
  simpa using ((hm (K := ℤ)).irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hz

structure Closed where
  E : Residue
  x : E.K
  y : E.K
  z : E.K
  unit : x = 1 ∨ y = 1 ∨ z = 1
  equation : form x y z = 0
  generates : Algebra.adjoin ℚ {x,y,z} = ⊤

def size (p : Closed) := p.E.dim

theorem point_at_infinity {n : ℕ} (hn : 2 ≤ n) (hu : n ≤ 3) :
    ∃ p : Closed, size p = n ∧ p.y = 1 ∧ p.z = 0 ∧ p.x^n + p.x + 1 = 0 := by
  obtain ⟨hi,hd⟩ := factor_cert hn hu
  obtain ⟨E,u,he,hr,hg⟩ := residue_root hi
  have h : u^n + u + 1 = 0 := by simpa [add_assoc] using hr
  have hf : form u 1 0 = 0 := by
    have hh : n = 2 ∨ n = 3 := by omega
    rcases hh with rfl | rfl <;> simp [form,h]
  exact ⟨⟨E,u,1,0,Or.inr (Or.inl rfl),hf,generated_pair hg _ (by simp)⟩,
    he.trans hd,rfl,rfl,h⟩

theorem signed_cycle :
    ∃ P Q : Closed, size P = 3 ∧ size Q = 2 ∧
      degree size (Finsupp.single P 1 - Finsupp.single Q 1) = 1 := by
  obtain ⟨P,hP,_⟩ := point_at_infinity (n := 3) (by decide) (by decide)
  obtain ⟨Q,hQ,_⟩ := point_at_infinity (n := 2) (by decide) (by decide)
  refine ⟨P,Q,hP,hQ,?_⟩
  rw [map_sub,degree_point,degree_point,hP,hQ]
  norm_num

theorem index_one : index size = 1 := by
  obtain ⟨_,_,_,_,hz⟩ := signed_cycle
  exact (index_one_iff size).mpr ⟨_,hz⟩

end Quintic
end K3TranscendentalBrauerAndZeroCycles
end

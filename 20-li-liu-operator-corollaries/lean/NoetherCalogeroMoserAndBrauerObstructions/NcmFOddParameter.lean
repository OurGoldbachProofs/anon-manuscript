import NoetherCalogeroMoserAndBrauerObstructions.NcmFRankTwo
import NoetherCalogeroMoserAndBrauerObstructions.NcmFOddScale

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section

open IntermediateField Signed Equiv.Perm

variable (k : Type*) [Field k] (n : ℕ)

theorem root_sum_mem_sym :
    (∑ i, rootVar k n i) ∈ symField k n := by
  apply (mem_symField k n _).mpr
  intro σ
  simp only [map_sum, permAction_rootVar]
  exact Equiv.sum_comp σ _

theorem y_sum_nonzero (hn : 1 ≤ n) : (∑ i, y k n i) ≠ 0 := by
  have h := ((elemVar_independent k n).transcendental ⟨0, hn⟩).ne_zero
  change algebraMap _ (ratField k n) (MvPolynomial.esymm (Fin n) k 1) ≠ 0 at h
  rw [MvPolynomial.esymm_one, map_sum] at h
  change (∑ i, rootVar k n i) ≠ 0 at h
  have h' : substitute k n (∑ i, rootVar k n i) ≠ 0 :=
    (map_ne_zero_iff (substitute k n) (substitute k n).injective).mpr h
  simpa only [map_sum, substitute_root] using h'

theorem scaleWeight_mem_sym (e : ℕ) :
    scaleWeight e (rootVar k n) ∈ symField k n := by
  have hp : (∏ i, rootVar k n i) ∈ symField k n := by
    apply (mem_symField k n _).mpr
    intro σ
    simp only [map_prod, permAction_rootVar]
    exact Equiv.prod_comp σ _
  exact (symField k n).mul_mem hp (pow_mem (discriminant_mem_sym k n) _)

theorem scaleWeight_substitute (e : ℕ) :
    scaleWeight e (y k n) = (productRoot k n * delta k n ^ e) ^ 2 := by
  simp only [scaleWeight, delta, orientedProduct, productRoot, map_prod, map_sub,
    substitute_root, mul_pow, Finset.prod_pow, y]
  simp only [← pow_mul, mul_comm e 2]

theorem scaleWeight_member (K : IntermediateField k (ratField k n)) (e : ℕ)
    (z : Fin n → ratField k n) (h : ∀ i, z i ∈ K) : scaleWeight e z ∈ K := by
  apply K.mul_mem (K.prod_mem fun i _ => h i)
  exact pow_mem (pow_mem (K.prod_mem fun _ _ => K.sub_mem (h _) (h _)) _) _

theorem odd_scale_field (e m : ℕ) (he : scaleDegree n e = 2*m + 1)
    (t : ratField k n) (ht : t ≠ 0) (ht' : scaleWeight e (y k n) = t ^ 2)
    (s : ratField k n) (hs : s ≠ 0) (hs' : s = (∑ i, y k n i)^m / t)
    (K : IntermediateField k (ratField k n)) (hK : ∀ i, s * y k n i ∈ K) :
    s ∈ K := by
  have h := scaleWeight_member k n K e _ hK
  rw [scaleWeight_dilate, he, ht'] at h
  have hu := K.sum_mem (t := Finset.univ) (fun i _ => hK i)
  rw [← Finset.mul_sum] at hu
  rw [← scale_recovery _ _ _ m ht hs hs']
  exact K.div_mem (pow_mem hu _) h

end

end NoetherCalogeroMoserAndBrauerObstructions

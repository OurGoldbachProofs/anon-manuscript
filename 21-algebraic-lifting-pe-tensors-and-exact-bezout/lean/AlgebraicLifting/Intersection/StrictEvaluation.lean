import AlgebraicLifting.Intersection.StrictDifference
import AlgebraicLifting.Intersection.FaceParts
import AlgebraicLifting.Intersection.FaceMin
import AlgebraicLifting.Intersection.LocalSlices

/-! # A boundary functional independent of the local torus algebras -/
noncomputable section
namespace AlgebraicLifting.Intersection.Strict
open MixedVolume MvPolynomial Finset
open scoped Pointwise

variable {K : Type} [Field K]
    {P : Fin 2 → MixedVolume.Poly (Fin 2)} {B : Set (Fin 2 → ℝ)}
    {f : Fin 2 → MvPolynomial (Fin 2) K}
    {w : Fin 2 → ℤ} {t : ℝ} {y : Fin 2 → K}

def functional (w : Fin 2 → ℤ) (t : ℝ) (y : Fin 2 → K) :
    MvPolynomial (Fin 2) K →ₗ[K] K := (aeval y).toLinearMap.comp (facePart w t)

theorem functional_apply (w : Fin 2 → ℤ) (t : ℝ) (y : Fin 2 → K)
    (p : MvPolynomial (Fin 2) K) : functional w t y p = eval y (facePart w t p) := by
  rw [functional,LinearMap.comp_apply,AlgHom.toLinearMap_apply,aeval_eq_eval]

theorem kills_product {U : Set (Fin 2 → ℝ)} (h : IsBottom w (B + U) t)
    (hb : ∃ b, IsBottom w B b) (Q : MixedVolume.Poly (Fin 2)) (he : U = Q.body)
    (p q : MvPolynomial (Fin 2) K) (hp : p ∈ MixedVolume.slice K Q.body)
    (hq : q ∈ MixedVolume.slice K B) (hz : eval y (initialForm Q w p) = 0) :
    functional w t y (p*q) = 0 := by
  subst U
  obtain ⟨b,hb⟩ := hb
  obtain ⟨s,hs⟩ := bottom_poly w Q
  rw [functional_apply,h.unique (hb.add hs), add_comm, facePart_mul w s b p q
    (fun e hm => hs.2 _ (MixedVolume.mem_slice.mp hp e hm))
    (fun e hm => hb.2 _ (MixedVolume.mem_slice.mp hq e hm)),
    facePart_initial w s Q p hp hs.1 hs.2,map_mul,hz,zero_mul]

theorem kills_rows (hs : ∀ i, f i ∈ MixedVolume.slice K (P i).body)
    (hb : ∃ b, IsBottom w B b) (hy : TorusZero (fun i => initialForm (P i) w (f i)) y)
    (n : Fin 2 →₀ ℕ) (ht : IsBottom w (cell P B (n+step 0+step 1)) t)
    {a : MvPolynomial (Fin 2) K} (ha : a ∈ both P B f (n+step 0+step 1)) :
    functional w t y a = 0 ∧ a ∈ Ideal.span (Set.range f) := by
  have hbot (d) : ∃ c, IsBottom w (cell P B d) c := by
    obtain ⟨b,bh⟩ := hb
    obtain ⟨s,sh⟩ := bottom_region w P d
    exact ⟨_,bh.add sh⟩
  obtain ⟨p,hp,r,hr,rfl⟩ := mem_addRow_step.mp ha
  rw [add_right_comm,first_eq] at hp
  obtain ⟨q,hq,rfl⟩ := hp
  change functional w t y (f 0 * q + f 1 * r) = 0 ∧
    f 0 * q + f 1 * r ∈ Ideal.span (Set.range f)
  constructor
  · have h0 := ht
    rw [add_right_comm,cell_step] at h0
    rw [cell_step] at ht
    rw [map_add, kills_product h0 (hbot _) (P 0) rfl _ _ (hs 0) hq (hy.2 0),
      kills_product ht (hbot _) (P 1) rfl _ _ (hs 1) hr (hy.2 1), zero_add]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_range_self 0)))
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_range_self 1)))

theorem boundary_value {Q : Set (Fin 2 → ℝ)} (h : IsBottom w Q t) (hy : ∀ i, y i ≠ 0) :
    ∃ p ∈ MixedVolume.slice K Q, functional w t y p ≠ 0 := by
  obtain ⟨u,hu,he⟩ := h.1
  refine ⟨atom K u, atom_mem K hu, ?_⟩
  rw [functional_apply, ← he, facePart_atom]
  exact eval_term_ne _ _ hy

end AlgebraicLifting.Intersection.Strict

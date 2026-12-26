import AlgebraicLifting.Convex.Zonotope
import AlgebraicLifting.Intersection.BernsteinEquality
import AlgebraicLifting.Intersection.FaceMin
import AlgebraicLifting.Intersection.FaceParts

/-! Exact exposed-face equations for products of lattice binomials. -/
set_option Elab.async false
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace AlgebraicLifting.Convex
open MeasureTheory Filter Topology Finset MixedVolume
open scoped Pointwise
variable {ι : Type} [Fintype ι]
open MvPolynomial Intersection
variable {α K : Type} [Field K]

def binomial (v : ι → ℕ) (c : K) := atom K v - c • atom K (0 : ι → ℕ)

theorem constant_atom (K : Type) [Field K] : atom K (0 : ι → ℕ) = 1 := by
  simp [atom,Core.term,monomial_zero',
    show Finsupp.equivFunOnFinite.symm (0 : ι → ℕ) = 0 by ext; simp]

theorem binomial_mem (v : ι → ℕ) (c : K) :
    binomial v c ∈ MixedVolume.slice K (segment ℝ 0 (embed v)) := by
  classical
  rw [← hull_edge]
  exact Submodule.sub_mem _ (atom_mem K (hull_mem (by simp)))
    (Submodule.smul_mem _ _ (atom_mem K (hull_mem (by simp))))

theorem atom_part (v : ι → ℕ) (w : ι → ℤ) (t : ℝ) :
    facePart w t (atom K v) = if heightAt w (embed v) = t then atom K v else 0 := by
  classical
  ext e
  rw [coeff_facePart,atom,Core.term,coeff_monomial]
  by_cases h : Finsupp.equivFunOnFinite.symm v = e
  · subst e
    split <;> simp_all [show ⇑(Finsupp.equivFunOnFinite.symm v) = v from
      Finsupp.equivFunOnFinite.apply_symm_apply v]
  by_cases ht : heightAt w (embed v) = t <;> simp [h,ht,coeff_monomial]

theorem binomial_face (v : ι → ℕ) {c : K} (hc : c ≠ 0) (w : ι → ℤ)
    (x : ι → K) (hx : ∀ j, x j ≠ 0) :
    ∃ t, IsBottom w (segment ℝ 0 (embed v)) t ∧
      (eval x (facePart w t (binomial v c)) = 0 ↔
        orderAt w v = 0 ∧ eval x (atom K v) = c) := by
  classical
  let P : MixedVolume.Poly ι := ⟨{0,v},by simp⟩
  obtain ⟨t,ht⟩ := bottom_poly w P
  have hz : heightAt w (embed 0) = 0 := by simp [heightAt,embed]
  have ht0 : t ≤ 0 := (ht.2 _ (hull_mem (show 0 ∈ P.verts by simp [P]))).trans_eq hz
  have htv : t ≤ heightAt w (embed v) := ht.2 _ (hull_mem (show v ∈ P.verts by simp [P]))
  have he : t = 0 ∨ t = heightAt w (embed v) := by
    have l : P.body ⊆ {z | min 0 (heightAt w (embed v)) ≤ heightAt w z} := by
      apply convexHull_min _ (convex_halfSpace_ge (heightAt_linear w) _)
      rintro _ ⟨y,hy,rfl⟩
      rcases mem_insert.mp hy with rfl|hy
      · rw [Set.mem_ofPred_eq,hz]; exact min_le_left _ _
      have hy' : y = v := mem_singleton.mp hy
      subst y
      exact min_le_right (0:ℝ) (heightAt w (embed v))
    obtain ⟨z,hz',hez⟩ := ht.1
    have h := le_antisymm (le_min ht0 htv) ((show min 0 _ ≤ heightAt w (embed z) from l hz').trans_eq hez)
    exact (min_choice _ _).imp (h.trans ·) (h.trans ·)
  have hv : eval x (atom K v) ≠ 0 := eval_term_ne _ x hx
  refine ⟨t,by rw [← hull_edge]; exact ht,?_⟩
  rw [binomial,map_sub,map_smul,atom_part,atom_part,hz,constant_atom,heightAt_embed]
  rw [heightAt_embed] at he
  by_cases h : orderAt w v = 0
  · have et : t = 0 := by simpa [h] using he
    simp [et,h,sub_eq_zero]
  rcases he with rfl|rfl
  · simp [h,hc]
  rw [ite_eq_right (show (0:ℝ) ≠ orderAt w v from Ne.symm (by exact_mod_cast h))]
  simp [h,hv]

def factorRow (v : α → ι → ℕ) (c : α → K) (s : Finset α) :=
  ∏ j ∈ s, binomial (v j) (c j)

def factorBody (v : α → ι → ℕ) (s : Finset α) :=
  ∑ j ∈ s, segment ℝ 0 (embed (v j))

theorem factor_mem (v : α → ι → ℕ) (c : α → K) (s : Finset α) :
    factorRow v c s ∈ MixedVolume.slice K (factorBody v s) := by
  classical
  unfold factorRow factorBody
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,sum_empty,← constant_atom]
    exact atom_mem _ (by change embed (0 : ι → ℕ) = 0; ext; simp [embed])
  | insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact mul_slice (binomial_mem _ _) ih

theorem factor_face (v : α → ι → ℕ) {c : α → K} (hc : ∀ j, c j ≠ 0)
    (w : ι → ℤ) (x : ι → K) (hx : ∀ j, x j ≠ 0) (s : Finset α) :
    ∃ t, IsBottom w (factorBody v s) t ∧
      (eval x (facePart w t (factorRow v c s)) = 0 ↔
        ∃ j ∈ s, orderAt w (v j) = 0 ∧ eval x (atom K (v j)) = c j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : embed (0 : ι → ℕ) = 0 := by ext; simp [embed]
    refine ⟨heightAt w (embed 0),⟨⟨0,by simp [factorBody,he],rfl⟩,?_⟩,?_⟩
    · intro z hz
      simp [factorBody] at hz
      rw [hz,he]
    rw [factorRow,prod_empty,← constant_atom,facePart_atom,constant_atom]
    simp
  | insert i s hi ih =>
    obtain ⟨u,hu,eu⟩ := binomial_face (v i) (hc i) w x hx
    obtain ⟨t,ht,et⟩ := ih
    have he : factorRow v c (insert i s) = binomial (v i) (c i) * factorRow v c s :=
      prod_insert hi
    refine ⟨u+t,by rw [factorBody,sum_insert hi]; exact hu.add ht,?_⟩
    rw [he,facePart_mul w u t _ _
      (fun e h => hu.2 _ (mem_slice.mp (binomial_mem _ _) e h))
      (fun e h => ht.2 _ (mem_slice.mp (factor_mem _ _ _) e h)),map_mul,mul_eq_zero,eu,et]
    simp

end AlgebraicLifting.Convex

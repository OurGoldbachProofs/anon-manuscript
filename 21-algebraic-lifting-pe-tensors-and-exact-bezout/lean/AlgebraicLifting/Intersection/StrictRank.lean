import AlgebraicLifting.Intersection.StrictEvaluation

/-! # One extra independent class from an exposed face -/
noncomputable section
namespace AlgebraicLifting.Intersection.Strict
open MixedVolume MvPolynomial Finset
open scoped Pointwise

variable {ι K A S : Type} [Field K] [Fintype A]

theorem interior_shift [Fintype ι] {w : ι → ℤ} {B C R : Set (ι → ℝ)} {t s : ℝ}
    {u : ι → ℕ} (hu : ∀ x ∈ B, embed u + x ∈ C ∧ t < heightAt w (embed u + x))
    (hr : IsBottom w R s) {p q : MvPolynomial ι K}
    (hp : p ∈ MixedVolume.slice K B) (hq : q ∈ MixedVolume.slice K R) :
    p * (atom K u * q) ∈ MixedVolume.slice K (C + R) ∧
      facePart w (t+s) (p * (atom K u * q)) = 0 := by
  let T := {x ∈ C | t < heightAt w x}
  have h : atom K u * p ∈ MixedVolume.slice K T := by
    have hh := mul_slice (atom_mem K (show embed u ∈ ({embed u} : Set (ι → ℝ)) from rfl)) hp
    refine MixedVolume.mem_slice.mpr fun e he => ?_
    obtain ⟨_,hx,y,hy,eq⟩ := Set.mem_add.mp (MixedVolume.mem_slice.mp hh e he)
    obtain rfl := Set.mem_singleton_iff.mp hx
    rw [← eq]
    exact hu y hy
  rw [← mul_assoc,mul_comm p]
  constructor
  · exact mul_slice (MixedVolume.mem_slice.mpr fun e he =>
      (MixedVolume.mem_slice.mp h e he).1) hq
  rw [facePart_mul w t s _ _ (fun e he => (MixedVolume.mem_slice.mp h e he).2.le)
    (fun e he => hr.2 _ (MixedVolume.mem_slice.mp hq e he)),
    facePart_zero _ _ _ (fun e he => (MixedVolume.mem_slice.mp h e he).2),zero_mul]

theorem extra_rank {W J : Family ι K} {n : ι →₀ ℕ}
    (hfin : FiniteDimensional K (W n)) (hle : J ≤ W)
    (f : ι → MvPolynomial ι K) (x : S → ι → K)
    (p : A → MvPolynomial ι K)
    (hp : ∀ c : A → K, (∀ s, algebraMap _ (pointRing (x s)) (∑ b, c b • p b) ∈
      equationIdeal f (x s)) → ∀ b, c b = 0)
    (q : MvPolynomial ι K) (hq : ∀ s, eval (x s) q ≠ 0)
    (L : MvPolynomial ι K →ₗ[K] K) (a : MvPolynomial ι K) (ha : a ∈ W n) (hv : L a ≠ 0)
    (hm : ∀ b, p b * q ∈ W n ∧ L (p b * q) = 0)
    (hj : ∀ z ∈ J n, L z = 0 ∧ z ∈ Ideal.span (Set.range f)) :
    Fintype.card A + 1 ≤ dimension W J n := by
  let v (i : Option A) := i.elim a (fun b => p b * q)
  rw [← Fintype.card_option]
  refine dimension_of_independent hfin hle v (fun i => ?_) ?_
  · cases i with
    | none => exact ha
    | some b => exact (hm b).1
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have hj' : (∑ i, c i • v i) ∈ J n := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (J n).mkQ _ = 0
    rw [map_sum]
    simpa only [map_smul] using hc
  obtain ⟨hL,hI⟩ := hj _ hj'
  have h0 : c none = 0 := by
    rw [Fintype.sum_option, map_add, map_smul, map_sum] at hL
    simp only [v, Option.elim_none, Option.elim_some, map_smul, (hm _).2,
      mul_zero, sum_const_zero, add_zero, smul_eq_mul] at hL
    exact (mul_eq_zero.mp hL).resolve_right hv
  rw [Fintype.sum_option, h0, zero_smul, zero_add] at hI
  have he : (∑ b, c (some b) • p b) * q ∈ Ideal.span (Set.range f) := by
    rw [sum_mul]
    simp only [smul_mul_assoc]
    exact hI
  have hh := hp (fun b => c (some b)) (fun s => local_unit_cancel (x s) q _ (hq s) _
    (Ideal.mem_map_of_mem _ he))
  rintro (_|b)
  · exact h0
  exact hh b

end AlgebraicLifting.Intersection.Strict

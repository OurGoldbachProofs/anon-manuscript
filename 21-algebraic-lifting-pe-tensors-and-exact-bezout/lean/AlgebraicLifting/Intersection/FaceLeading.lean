import AlgebraicLifting.Intersection.FaceOrders

/-! # Initial terms under an integral weighting

The normalization uses the minimum on the whole input polytope, including
the case in which no exponent of the row lies on its exposed face. -/

noncomputable section
namespace AlgebraicLifting.Intersection
open MvPolynomial MixedVolume IsLocalRing

variable {ι K E : Type} [Field K] [Field E] [Algebra K E]

section
variable [Fintype ι]

def orderAt (w : ι → ℤ) (u : ι → ℕ) : ℤ := ∑ j, w j * u j

theorem heightAt_embed (w : ι → ℤ) (u : ι → ℕ) :
    heightAt w (embed u) = (orderAt w u : ℝ) := by
  simp [heightAt,embed,orderAt]

theorem heightAt_linear (w : ι → ℤ) : IsLinearMap ℝ (heightAt w) := by
  let v := fun i => (w i : ℝ)
  exact ⟨dotProduct_add v, fun c y => dotProduct_smul c v y⟩

theorem minimum_order (P : MixedVolume.Poly ι) (w : ι → ℤ) :
    ∃ a : ℤ, ∀ u : ι → ℕ, embed u ∈ P.body →
      a ≤ orderAt w u ∧ (embed u ∈ lowerFace P w ↔ orderAt w u = a) := by
  obtain ⟨v,hv,hmin⟩ := P.verts.exists_min_image (orderAt w) P.ne
  have hlow : P.body ⊆ {x | (orderAt w v : ℝ) ≤ heightAt w x} := by
    apply convexHull_min _ (convex_halfSpace_ge (heightAt_linear w) _)
    rintro _ ⟨y,hy,rfl⟩
    change (orderAt w v : ℝ) ≤ heightAt w (embed y)
    rw [heightAt_embed]
    exact Int.cast_le.mpr (hmin y hy)
  refine ⟨orderAt w v, fun u hu => ?_⟩
  have hle : (orderAt w v : ℝ) ≤ heightAt w (embed u) := hlow hu
  rw [heightAt_embed] at hle
  refine ⟨Int.cast_le.mp hle, fun he => ?_, fun he => ⟨hu,fun y hy => ?_⟩⟩
  · have hh := he.2 _ (hull_mem hv)
    rw [heightAt_embed,heightAt_embed] at hh
    exact Int.cast_injective (α := ℝ) (le_antisymm hh hle)
  rw [heightAt_embed, he]
  exact hlow hy

theorem prod_zpow_order (w : ι → ℤ) (u : ι → ℕ) {π : E} (hπ : π ≠ 0) :
    ∏ i, (π ^ w i) ^ u i = π ^ orderAt w u := by
  classical
  unfold orderAt
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,zpow_add₀ hπ,ih,zpow_mul,
      zpow_natCast]

end

variable (A : ValuationSubring E)

theorem normalize_coordinates {π : E} (hπ : π ≠ 0)
    (w : ι → ℤ) (x : ι → E) (hx : ∀ i, A.valuation (x i) = A.valuation π ^ w i) :
    ∃ u : ι → A, (∀ i, x i = π ^ w i * (u i : E)) ∧ ∀ i, residue A (u i) ≠ 0 := by
  have ht (i : ι) : A.valuation (x i / π ^ w i) = 1 := by
    have hv : A.valuation π ≠ 0 := A.valuation.ne_zero_iff.mpr hπ
    rw [map_div₀, hx, map_zpow₀, div_self (zpow_ne_zero _ hv)]
  let u (i : ι) : A := ⟨_,A.mem_of_valuation_le_one _ (ht i).le⟩
  refine ⟨u, fun i => ?_,fun i => ?_⟩
  · exact (mul_div_cancel₀ _ (zpow_ne_zero _ hπ)).symm
  rw [Ne, residue_eq_zero_iff, A.valuation_lt_one_iff]
  exact (ht i).ge.not_gt

variable [A.valuation.IsTrivialOn K]

theorem residue_aeval (u : ι → A) (p : MvPolynomial ι K) :
    residue A (aeval u p) = aeval (fun i => residue A (u i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [aeval_C,aeval_C]; rfl
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X p j hp => rw [map_mul,map_mul,hp,map_mul,aeval_X,aeval_X]

variable [Fintype ι]

theorem scale_monomial {π : E} (hπ : π ≠ 0)
    (w : ι → ℤ) (x : ι → E) (u : ι → A) (hx : ∀ i, x i = π ^ w i * (u i : E))
    (a : ℤ) (d : ι →₀ ℕ) (c : K) :
    π ^ (-a) * aeval x (monomial d c) =
      π ^ (orderAt w d - a) * A.subtype (aeval u (monomial d c)) := by
  rw [aeval_monomial,aeval_monomial,Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp),map_mul,map_prod]
  have he : A.subtype (algebraMap K A c) = algebraMap K E c := rfl
  simp_rw [hx,mul_pow,map_pow]
  rw [Finset.prod_mul_distrib, prod_zpow_order w d hπ, he, sub_eq_add_neg, zpow_add₀ hπ]
  change _ = _ * (_ * ∏ i, (u i : E) ^ d i)
  ring

theorem scale_term {π : E} (hπ : π ≠ 0) (hπ' : A.valuation π < 1)
    (w : ι → ℤ) (x : ι → E) (u : ι → A) (hx : ∀ i, x i = π ^ w i * (u i : E))
    (a : ℤ) (d : ι →₀ ℕ) (c : K) (ha : a ≤ orderAt w d) :
    ∃ b : A, A.subtype b = π ^ (-a) * aeval x (monomial d c) ∧
      residue A b = if orderAt w d = a then
        aeval (fun i => residue A (u i)) (monomial d c) else 0 := by
  rw [scale_monomial A hπ w x u hx]
  have hp : 0 < A.valuation π := pos_iff_ne_zero.mpr (A.valuation.ne_zero_iff.mpr hπ)
  let t : A := ⟨π ^ (orderAt w d - a),A.mem_of_valuation_le_one _
    (by rw [map_zpow₀]; exact zpow_le_one₀ hp hπ'.le (sub_nonneg.mpr ha))⟩
  refine ⟨t * aeval u (monomial d c), map_mul _ _ _, ?_⟩
  rw [map_mul,residue_aeval]
  split
  · next he =>
    have ht : t = 1 := Subtype.ext (show π ^ (orderAt w d - a) = (1 : E) by simp [he])
    rw [ht, map_one, one_mul]
  · next he =>
    have ht : residue A t = 0 := by
      rw [residue_eq_zero_iff, A.valuation_lt_one_iff]
      change A.valuation (π ^ (orderAt w d - a)) < 1
      rw [map_zpow₀]
      exact zpow_lt_one₀ hp hπ' (sub_pos.mpr (lt_of_le_of_ne ha (Ne.symm he)))
    rw [ht,zero_mul]

end AlgebraicLifting.Intersection

import AlgebraicLifting.Intersection.FaceMin
import AlgebraicLifting.MixedVolume.BlockDegrees
import AlgebraicLifting.Intersection.NewtonProduct

/-! The support function and exposed faces of products of coordinate simplices. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.ProjectiveEq

open MvPolynomial MixedVolume Intersection Finset

variable {γ β K : Type} [Fintype γ] [DecidableEq β] [Field K]
  {t : γ → β} {w : γ → ℤ} {b : β → ℤ}

/-- In each block the origin competes with its coordinate vertices. -/
def Minima (t : γ → β) (w : γ → ℤ) (b : β → ℤ) : Prop :=
  (∀ j, b j ≤ 0) ∧ (∀ i, b (t i) ≤ w i) ∧
    ∀ j, b j ≠ 0 → ∃ i, t i = j ∧ w i = b j

theorem minima_exist (t : γ → β) (w : γ → ℤ) : ∃ b, Minima t w b := by
  let s j := insert 0 ((univ.filter fun i => t i = j).image w)
  choose b hb hm using fun j => (s j).exists_min_image id ⟨0, mem_insert_self ..⟩
  refine ⟨b, fun j => hm j _ (mem_insert_self ..), fun i => hm (t i) _
    (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, rfl⟩))), ?_⟩
  intro j hj
  obtain ⟨i,hi,he⟩ := mem_image.mp ((mem_insert.mp (hb j)).resolve_left hj)
  exact ⟨i,(mem_filter.mp hi).2,he⟩

theorem Minima.single [Fintype β] (h : Minima t w b) (j : β) (n : ℕ) :
    IsBottom w (blockPoly t (Pi.single j n)) (b j * (n : ℝ)) := by
  classical
  have hz : embed (0 : γ → ℕ) = 0 := by ext; simp [embed]
  have he (i : γ) : heightAt w (embed (Pi.single i n)) = w i * (n : ℝ) := by
    simp [heightAt,embed,Pi.single_apply,mul_ite]
  constructor
  · by_cases hj : b j = 0
    · refine ⟨0, by rw [hz]; exact zero_mem_blockPoly _ _, ?_⟩
      rw [hz,(heightAt_linear w).map_zero,hj,Int.cast_zero,zero_mul]
    obtain ⟨i,hi,hw⟩ := h.2.2 j hj
    exact ⟨_,hi ▸ blockSingle_vertex t i n, (he i).trans (by rw [hw])⟩
  rw [blockSingle_hull]
  apply convexHull_min _ (convex_halfSpace_ge (heightAt_linear w) _)
  rintro _ ⟨v,hv,rfl⟩
  rcases mem_insert.mp hv with rfl|hv
  · change (b j : ℝ) * n ≤ heightAt w (embed (0 : γ → ℕ))
    rw [hz,(heightAt_linear w).map_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr (h.1 j)) (Nat.cast_nonneg _)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  change (b j : ℝ) * n ≤ heightAt w (embed (Pi.single i n))
  rw [he, ← (mem_filter.mp hi).2]
  exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr (h.2.1 i)) (Nat.cast_nonneg _)

variable [Fintype β]

def floorHeight (b : β → ℤ) (d : β → ℕ) : ℝ := ∑ j, (b j : ℝ) * d j

theorem floorHeight_single (b : β → ℤ) (j : β) (n : ℕ) :
    floorHeight b (Pi.single j n) = (b j : ℝ) * n := by
  simp [floorHeight,Pi.single_apply,mul_ite]

theorem Minima.bottom (h : Minima t w b) (d : β → ℕ) :
    IsBottom w (blockPoly t d) (floorHeight b d) := by
  have aux (s : Finset β) : IsBottom w (blockPoly t (∑ j ∈ s, Pi.single j (d j)))
      (∑ j ∈ s, (b j : ℝ) * d j) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [sum_empty,sum_empty,blockPoly_zero]
      have he : embed (0 : γ → ℕ) = 0 := by ext; simp [embed]
      exact ⟨⟨0,he,by rw [he,(heightAt_linear w).map_zero]⟩,
        fun x hx => by rw [Set.mem_zero.mp hx,(heightAt_linear w).map_zero]⟩
    | @insert j s hj ih =>
      rw [sum_insert hj,sum_insert hj,← blockPoly_add]
      exact (h.single j (d j)).add ih
  have he : (∑ j, Pi.single j (d j)) = d := by
    ext i
    rw [Finset.sum_apply i univ (fun j => (Pi.single j (d j) : β → ℕ)),Fintype.sum_pi_single]
  simpa only [he,floorHeight] using aux univ

def faceWeight (w : γ → ℤ) (i : γ) : ℝ := -(w i : ℝ)

theorem faceWeight_apply (w : γ → ℤ) (e : γ →₀ ℕ) :
    Finsupp.weight (faceWeight w) e = -heightAt w (embed e) := by
  simp [Finsupp.weight_eq_sum,faceWeight,heightAt,embed,mul_comm]

variable {d : β → ℕ} {p : MvPolynomial γ K}

theorem Minima.bound (h : Minima t w b) (hp : p ∈ MixedVolume.slice K (blockPoly t d))
    (e : γ →₀ ℕ) (he : e ∈ p.support) :
    Finsupp.weight (faceWeight w) e ≤ -floorHeight b d := by
  rw [faceWeight_apply,neg_le_neg_iff]
  exact (h.bottom d).2 _ (mem_slice.mp hp e he)

theorem Minima.initial (h : Minima t w b) {P : MixedVolume.Poly γ}
    (hP : P.body = blockPoly t d) (hp : p ∈ MixedVolume.slice K (blockPoly t d)) :
    initialForm P w p = weightedHomogeneousComponent (faceWeight w) (-floorHeight b d) p := by
  classical
  ext e
  rw [coeff_initialForm,coeff_weightedHomogeneousComponent,faceWeight_apply]
  by_cases he : e ∈ p.support
  · have hu := mem_slice.mp hp e he
    have hm : embed e ∈ lowerFace P w ↔ -heightAt w (embed e) = -floorHeight b d := by
      rw [neg_inj]
      obtain ⟨⟨v,hv,he'⟩,hl⟩ := h.bottom d
      constructor
      · intro hmin
        exact le_antisymm ((hmin.2 _ (hP.symm ▸ hv)).trans_eq he') (hl _ hu)
      intro heq
      exact ⟨hP.symm ▸ hu, fun y hy => heq.le.trans (hl y (hP ▸ hy))⟩
    simp only [hm]
  simp [notMem_support_iff.mp he]

end AlgebraicLifting.ProjectiveEq

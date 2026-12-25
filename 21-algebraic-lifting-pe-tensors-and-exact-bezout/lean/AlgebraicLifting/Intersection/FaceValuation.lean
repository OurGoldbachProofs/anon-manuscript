import AlgebraicLifting.Intersection.FaceResidue

/-! # Excluding a boundary point over an arbitrary valuation ring -/
noncomputable section
namespace AlgebraicLifting.Intersection
open MvPolynomial MixedVolume IsLocalRing

variable {ι K F : Type} [Fintype ι] [Field K] [Field F] [Algebra K F]

theorem order_face_of_vertex (P : MixedVolume.Poly ι) (w : ι → ℤ)
    (c : ℤ) (hle : ∀ v ∈ P.verts, c ≤ orderAt w v)
    (he : ∃ v ∈ P.verts, orderAt w v = c)
    (u : ι → ℕ) (hu : embed u ∈ P.body) :
    embed u ∈ lowerFace P w ↔ orderAt w u = c := by
  obtain ⟨v,hv,hc⟩ := he
  have hlow : P.body ⊆ {x | (c : ℝ) ≤ heightAt w x} := by
    apply convexHull_min _ (convex_halfSpace_ge (heightAt_linear w) _)
    rintro _ ⟨y,hy,rfl⟩
    change (c : ℝ) ≤ heightAt w (embed y)
    rw [heightAt_embed]
    exact Int.cast_le.mpr (hle y hy)
  constructor
  · intro h
    have hh := h.2 _ (hull_mem hv)
    have hle' : (c : ℝ) ≤ heightAt w (embed u) := hlow hu
    rw [heightAt_embed,heightAt_embed,hc] at hh
    rw [heightAt_embed] at hle'
    exact Int.cast_injective (α := ℝ) (le_antisymm hh hle')
  intro h
  refine ⟨hu,fun y hy => ?_⟩
  rw [heightAt_embed,h]
  exact hlow hy

/-- If normalized monomials are integral, each row has a unit vertex,
and the normalized equations vanish in the residue field, then every
coordinate has valuation one. No rank or discreteness assumption is
needed on the valuation. -/
theorem BernsteinCondition.valuation_units [IsAlgClosed K]
    {P : ι → MixedVolume.Poly ι} {f : ι → MvPolynomial ι K}
    (hc : BernsteinCondition P f) (hs : ∀ i, f i ∈ slice K (P i).body)
    (A : ValuationSubring F) [A.valuation.IsTrivialOn K]
    (z x : ι → F) (hz : ∀ i, z i ≠ 0) (hx : ∀ j, x j ≠ 0)
    (hle : ∀ i (u : ι → ℕ), embed u ∈ (P i).body →
      A.valuation (z i * ∏ j, x j ^ u j) ≤ 1)
    (he : ∀ i, ∃ v ∈ (P i).verts, A.valuation (z i * ∏ j, x j ^ v j) = 1)
    (hf : ∀ i, A.valuation (z i * aeval x (f i)) < 1) :
    ∀ j, A.valuation (x j) = 1 := by
  classical
  let s (i : ι) := (P i).verts ∪ (f i).support.image Finsupp.equivFunOnFinite
  obtain ⟨w,c,hw,htag⟩ := taggedSigns A z x hz hx s
  suffices h : w = 0 from fun j => (hw j).mpr (congrFun h j)
  by_contra hne
  let D := AlgebraicClosure (ResidueField A)
  obtain ⟨χ,hχ⟩ := residue_character A D
  refine hc.noExtension w hne (χ ∘ x) (fun i => (map_ne_zero χ).mpr (hx i)) ?_
  intro i
  have hb (v) (hv : v ∈ (P i).verts) : c i ≤ orderAt w v :=
    (htag i v (Finset.mem_union_left _ hv)).2.mp (hle i _ (hull_mem hv))
  have hu : ∃ v ∈ (P i).verts, orderAt w v = c i := by
    obtain ⟨v,hv,h⟩ := he i
    exact ⟨v,hv,(htag i v (Finset.mem_union_left _ hv)).1.mp h⟩
  refine residue_initial A χ hχ (P i) (f i) (z i) x w (hz i)
    (fun d hd => hle i _ (mem_slice.mp (hs i) d hd)) ?_ (hf i)
  intro d hd
  have hd' : (d : ι → ℕ) ∈ s i :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem Finsupp.equivFunOnFinite hd)
  rw [order_face_of_vertex (P i) w (c i) hb hu _ (mem_slice.mp (hs i) d hd)]
  exact (htag i d hd').1

end AlgebraicLifting.Intersection

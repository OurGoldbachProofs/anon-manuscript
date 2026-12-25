import AlgebraicLifting.Intersection.FaceLeading
import AlgebraicLifting.MixedVolume.BlockGeometry

/-! # Integral minima and a strictly higher translated simplex

Minimizers add under Minkowski addition. For every nonzero weight the
unit simplex has an integral point strictly above its minimum. Adding
this point to the smaller simplex avoids the entire minimizing face. -/

noncomputable section
namespace AlgebraicLifting.Intersection
open MixedVolume
open scoped Pointwise
variable {ι : Type} [Fintype ι]

def IsBottom (w : ι → ℤ) (Q : Set (ι → ℝ)) (t : ℝ) : Prop :=
  (∃ u : ι → ℕ, embed u ∈ Q ∧ heightAt w (embed u) = t) ∧ ∀ x ∈ Q, t ≤ heightAt w x

variable {w : ι → ℤ} {Q R : Set (ι → ℝ)} {t s : ℝ}

theorem IsBottom.unique (h : IsBottom w Q t) (k : IsBottom w Q s) : t = s := by
  obtain ⟨u,hu,he⟩ := h.1
  obtain ⟨v,hv,hf⟩ := k.1
  exact le_antisymm ((h.2 _ hv).trans_eq hf) ((k.2 _ hu).trans_eq he)

theorem IsBottom.add (h : IsBottom w Q t) (k : IsBottom w R s) :
    IsBottom w (Q+R) (t+s) := by
  obtain ⟨u,hu,he⟩ := h.1
  obtain ⟨v,hv,hf⟩ := k.1
  refine ⟨⟨u+v,?_,?_⟩,?_⟩
  · rw [embed_add]
    exact Set.add_mem_add hu hv
  · rw [embed_add,(heightAt_linear w).map_add,he,hf]
  rintro _ ⟨x,hx,y,hy,rfl⟩
  rw [(heightAt_linear w).map_add]
  exact add_le_add (h.2 _ hx) (k.2 _ hy)

theorem IsBottom.dilate (h : IsBottom w Q t) (k : ℕ) :
    IsBottom w ((k : ℝ) • Q) (k*t) := by
  obtain ⟨u,hu,he⟩ := h.1
  have hf : embed (fun i => k * u i) = (k : ℝ) • embed u := by
    ext i
    simp [embed]
  refine ⟨⟨fun i => k * u i,?_,?_⟩,?_⟩
  · rw [hf]
    exact Set.smul_mem_smul_set hu
  · rw [hf,(heightAt_linear w).map_smul,he,smul_eq_mul]
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Set.mem_smul_set.mp hx
  rw [(heightAt_linear w).map_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (h.2 y hy) (Nat.cast_nonneg _)

theorem bottom_poly (w : ι → ℤ) (P : MixedVolume.Poly ι) : ∃ t, IsBottom w P.body t := by
  obtain ⟨u,hu,hmin⟩ := P.verts.exists_min_image (fun u => heightAt w (embed u)) P.ne
  refine ⟨heightAt w (embed u), ⟨u,hull_mem hu,rfl⟩,?_⟩
  have he : P.body ⊆ {x | heightAt w (embed u) ≤ heightAt w x} := by
    apply convexHull_min _ (convex_halfSpace_ge (heightAt_linear w) _)
    rintro _ ⟨v,hv,rfl⟩
    exact hmin v hv
  exact fun _ hx => he hx

theorem bottom_region (w : ι → ℤ) (P : ι → MixedVolume.Poly ι) (n : ι →₀ ℕ) :
    ∃ t, IsBottom w (region P n) t := by
  classical
  unfold region
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have he : embed (0 : ι → ℕ) = 0 := by ext; simp [embed]
    refine ⟨0,⟨0,?_,?_⟩,?_⟩
    · rw [he,Set.mem_zero]
    · rw [he,(heightAt_linear w).map_zero]
    intro x hx
    rw [Set.mem_zero.mp hx,(heightAt_linear w).map_zero]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    obtain ⟨t,ht⟩ := bottom_poly w (P i)
    obtain ⟨s,hs⟩ := ih
    exact ⟨_,(ht.dilate (n i)).add hs⟩

theorem bottom_simplex (w : ι → ℤ) (N : ℕ) :
    ∃ t, IsBottom w (blockPoly (fun _ : ι => ()) (fun _ => N)) t := by
  obtain ⟨V,hv,he⟩ := blockPoly_hull (fun _ : ι => ()) (fun _ => N)
  rw [he]
  exact bottom_poly w ⟨V,⟨_,hv⟩⟩

theorem above_unit [DecidableEq ι] (hw : w ≠ 0)
    (ht : IsBottom w (blockPoly (fun _ : ι => ()) (fun _ => 1)) t) :
    ∃ u : ι → ℕ, embed u ∈ blockPoly (fun _ : ι => ()) (fun _ => 1) ∧
      t < heightAt w (embed u) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
  have hz : embed (0 : ι → ℕ) = 0 := by ext; simp [embed]
  have h₀ : embed (0 : ι → ℕ) ∈ blockPoly (fun _ : ι => ()) (fun _ => 1) := by
    rw [hz]; exact zero_mem_blockPoly _ _
  have h₁ : embed (Pi.single i 1) ∈ blockPoly (fun _ : ι => ()) (fun _ => 1) := by
    have he : (fun _ : Unit => (1 : ℕ)) = Pi.single () 1 := by
      ext j
      cases j
      rw [Pi.single_eq_same]
    rw [he]
    exact blockSingle_vertex (fun _ : ι => ()) i 1
  have hne : heightAt w (embed 0) ≠ heightAt w (embed (Pi.single i 1)) := by
    rw [hz,(heightAt_linear w).map_zero,heightAt_embed,orderAt,Finset.sum_eq_single i]
    · rw [Pi.single_eq_same,Nat.cast_one,mul_one]
      exact_mod_cast (show (0 : ℤ) ≠ w i from Ne.symm hi)
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · simp
  rcases (ht.2 _ h₀).eq_or_lt with he|hh
  · exact ⟨_,h₁,(ht.2 _ h₁).lt_of_ne (he.symm ▸ hne)⟩
  exact ⟨_,h₀,hh⟩

theorem bottom_bump [DecidableEq ι] (w : ι → ℤ) (hw : w ≠ 0) (N : ℕ) :
    ∃ (u : ι → ℕ) (t : ℝ), IsBottom w (blockPoly (fun _ : ι => ()) (fun _ => N+1)) t ∧
      ∀ x ∈ blockPoly (fun _ : ι => ()) (fun _ => N),
        embed u + x ∈ blockPoly (fun _ : ι => ()) (fun _ => N+1) ∧
          t < heightAt w (embed u + x) := by
  obtain ⟨s,hs⟩ := bottom_simplex w 1
  obtain ⟨t,ht⟩ := bottom_simplex w N
  obtain ⟨u,hu,hgt⟩ := above_unit hw hs
  have h := ht.add hs
  rw [blockPoly_add] at h
  refine ⟨u,t+s,h,?_⟩
  intro x hx
  have hm := Set.add_mem_add hx hu
  rw [blockPoly_add,add_comm x] at hm
  refine ⟨hm,?_⟩
  rw [(heightAt_linear w).map_add,add_comm t]
  exact add_lt_add_of_lt_of_le hgt (ht.2 _ hx)

end AlgebraicLifting.Intersection

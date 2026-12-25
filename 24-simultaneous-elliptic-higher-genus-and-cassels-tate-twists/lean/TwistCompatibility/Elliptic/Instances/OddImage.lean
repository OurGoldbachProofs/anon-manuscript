import TwistCompatibility.Elliptic.Instances.Images
import TwistCompatibility.Elliptic.Instances.Model

noncomputable section
namespace TwistCompatibility.Elliptic.Descent
open Module Submodule
open Boundary (V vec form imageSet localSpace)
open TwistCompatibility.Genus2.Curves (matrix bits rowSpace rank_span nullity_eq)

theorem image_proof {m : Model} (hm : m ∈ models) {z : ℕ} (hz : z ∈ choices m.curve) :
    ∃ s, imageCheck m.curve z s = true := by
  have he : bases.map Prod.fst = models := rfl
  rw [← he] at hm
  obtain ⟨⟨n,t⟩,ht,rfl⟩ := List.mem_map.mp hm
  exact ⟨_,List.all_eq_true.mp (List.all_eq_true.mp check_images (n,t) ht) _ hz⟩

theorem rowSpace_eq (s : List ℕ) : rowSpace 8 s = localSpace s := by
  unfold rowSpace localSpace
  congr 1

theorem annihilator (s : List ℕ) (v : V) :
    v ∈ form.orthogonal (localSpace s) ↔ ∀ x ∈ s, form (vec x) v = 0 := by
  refine ⟨fun h x hx => h _ (Submodule.subset_span ⟨x,hx,rfl⟩),?_⟩
  intro h
  have he : localSpace s ≤ LinearMap.ker (form v) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact Boundary.alternating.eq_iff.mp (h x hx)
  exact fun y hy => Boundary.alternating.eq_iff.mp (he hy)

theorem local_iso (s : List ℕ) (h : Boundary.pairwiseZero s = true) :
    localSpace s ≤ form.orthogonal (localSpace s) := by
  apply Submodule.span_le.mpr
  intro v hv
  apply (annihilator s v).mpr
  exact fun x hx => Boundary.orthogonal_codes s h _ ⟨_,hx,rfl⟩ _ hv

def oddKernel (c : Curve) (z : ℕ) :=
  LinearMap.ker (matrix (dim c) (oddRows c z)).mulVecLin

def augKernel (c : Curve) (z : ℕ) (s : List ℕ) :=
  LinearMap.ker (matrix (dim c) (augRows c z s)).mulVecLin

theorem aug_mem (c : Curve) (z : ℕ) (s : List ℕ) (v : Fin (dim c) → F) :
    v ∈ augKernel c z s ↔ localization c v ∈ form.orthogonal (localSpace s) ∧
      v ∈ oddKernel c z := by
  rw [augKernel,rows_zero,augRows,List.forall_mem_append,List.forall_mem_map,
    annihilator,oddKernel,rows_zero]
  simp only [proj_apply]

def oddImage (c : Curve) (z : ℕ) := (oddKernel c z).map (localization c)

def lost (c : Curve) (z : ℕ) :=
  finrank F (oddKernel c z ⊓ LinearMap.ker (localization c) : Submodule F _)

theorem odd_dim (c : Curve) (z : ℕ) :
    finrank F (oddImage c z) + lost c z = finrank F (oddKernel c z) :=
  Genus2.restrictedRank _ _

theorem odd_image_eq {c : Curve} {z : ℕ} {s : List ℕ} (h : imageCheck c z s = true) :
    oddImage c z = localSpace s ∧ finrank F (oddImage c z) = 4 ∧
      oddImage c z ≤ form.orthogonal (oddImage c z) := by
  simp only [imageCheck,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hs,hr⟩,ho⟩,hi⟩,hri⟩,hj⟩,hrj⟩ := h
  have hs' : ∀ x ∈ s, x < 2^8 := hs
  have hdim : finrank F (localSpace s) = 4 := by
    rw [← rowSpace_eq,← rank_span _ _ hs']
    exact hr
  have hperp : form.orthogonal (localSpace s) = localSpace s := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq (local_iso s ho)
    rw [LinearMap.BilinForm.finrank_orthogonal Boundary.nonsingular,finrank_pi,
      Fintype.card_fin,hdim]
  have hO : ∀ x ∈ oddRows c z, x < 2^dim c :=
    fun x hx => hi _ (List.mem_append.mpr (Or.inr hx))
  have heq : augKernel c z s = oddKernel c z := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact fun v hv => ((aug_mem _ _ _ v).mp hv).2
    rw [augKernel,oddKernel,← nullity_eq _ _ hi,← nullity_eq _ _ hO,hri]
  have hsub : oddImage c z ≤ localSpace s := by
    rw [← hperp]
    rintro _ ⟨v,hv,rfl⟩
    exact ((aug_mem _ _ _ v).mp (heq.symm ▸ hv)).1
  have hlow : 4 ≤ finrank F (oddImage c z) := by
    have hk : (oddKernel c z ⊓ LinearMap.ker (localization c) : Submodule F _) ≤
        augKernel c z probes := by
      intro v hv
      rw [aug_mem,LinearMap.mem_ker.mp hv.2]
      exact ⟨zero_mem _,hv.1⟩
    have h1 : lost c z ≤ finrank F (augKernel c z probes) := Submodule.finrank_mono hk
    have h2 := odd_dim c z
    rw [augKernel,← nullity_eq _ _ hj,hrj] at h1
    rw [oddKernel,← nullity_eq _ _ hO] at h2
    have hn : Genus2.Curves.rank (augRows c z probes) ≤ dim c := by
      rw [rank_span _ _ hj]
      simpa using Submodule.finrank_le (rowSpace (dim c) (augRows c z probes))
    omega
  have he : oddImage c z = localSpace s := Submodule.eq_of_le_of_finrank_eq hsub
    (le_antisymm (Submodule.finrank_mono hsub) (hdim.le.trans hlow))
  rw [he]
  exact ⟨rfl,hdim,local_iso _ ho⟩

theorem lagrangian_image {m : Model} (hm : m ∈ models) {z : ℕ} (hz : z ∈ choices m.curve) :
    finrank F (oddImage m.curve z) = 4 ∧
    oddImage m.curve z ≤ form.orthogonal (oddImage m.curve z) := by
  obtain ⟨s,h⟩ := image_proof hm hz
  exact (odd_image_eq h).2

end TwistCompatibility.Elliptic.Descent

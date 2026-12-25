import CondensedAnalytic.OperatorIdeals.C3IsoCount

/-! Bounding the number of isotropic eigenlines outside the exceptional strata. -/
noncomputable section
namespace CondensedAnalytic.OperatorIdeals.Geometry
open Module Finset
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {E : Type} [AddCommGroup E] [Module (ZMod p) E]
  {B : LinearMap.BilinForm (ZMod p) E} {W : Submodule (ZMod p) E}
  {A : E →ₗ[ZMod p] E} {c : ZMod p} {j : ℕ}

lemma eigen_totally (hp : 3 ≤ p) (hs : B.IsSymm) (ha : Skew B A) (hc : c ≠ 0) :
    Totally B (Module.End.eigenspace A c) := by
  intro x hx y hy
  have h := ha x y
  rw [Module.End.mem_eigenspace_iff.mp hx,Module.End.mem_eigenspace_iff.mp hy,
    map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,
    smul_eq_mul,smul_eq_mul,hs.eq y x] at h
  have hz : (2:ZMod p)*(c*B x y) = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp h
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (odd_two hp))).resolve_left hc

variable [Fintype E]

lemma slice_dimension {d : ℕ} (h : d ≤ finrank (ZMod p) W) :
    ∃ U : Submodule (ZMod p) E, U ≤ W ∧ finrank (ZMod p) U = d := by
  let b := Module.finBasis (ZMod p) W
  let f : Fin d → E := W.subtype ∘ (b ∘ Fin.castLE h)
  have hf : LinearIndependent (ZMod p) f :=
    (b.linearIndependent.comp _ (Fin.castLE_injective h)).map' W.subtype W.ker_subtype
  refine ⟨Submodule.span (ZMod p) (Set.range f),Submodule.span_le.mpr ?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (b (Fin.castLE h i)).property
  exact (finrank_span_eq_card hf).trans (Fintype.card_fin d)

lemma eigen_sizes (hp : 3 ≤ p) (hs : B.IsSymm) (ha : Skew B A)
    (h : ¬ Bad B j A) (c : ZMod p) :
    finrank (ZMod p) (Module.End.eigenspace A c) ≤ j+1 ∨
    (finrank (ZMod p) (Module.End.eigenspace A c) ≤ j+2 ∧
      ¬ Totally B (Module.End.eigenspace A c)) := by
  by_cases hc : c = 0
  · subst c
    by_cases ht : Totally B (Module.End.eigenspace A 0)
    · left
      by_contra! he
      obtain ⟨U,hu,hd⟩ := slice_dimension he
      exact h (Or.inr ⟨U,0,hd,fun x hx y hy => ht x (hu hx) y (hu hy),
        fun _ hx => Module.End.mem_eigenspace_iff.mp (hu hx)⟩)
    right
    refine ⟨?_,ht⟩
    by_contra! he
    obtain ⟨U,hu,hd⟩ := slice_dimension he
    refine h (Or.inl ⟨U,hd,fun x hx => ?_⟩)
    rw [show A x = (0:ZMod p) • x from Module.End.mem_eigenspace_iff.mp (hu hx),zero_smul]
  left
  by_contra! he
  obtain ⟨U,hu,hd⟩ := slice_dimension he
  have ht := eigen_totally hp hs ha hc
  exact h (Or.inr ⟨U,c,hd,fun x hx y hy => ht x (hu hx) y (hu hy),
    fun _ hx => Module.End.mem_eigenspace_iff.mp (hu hx)⟩)

variable [DecidableEq E]

lemma scale_count {R : Finset E} (hx : ∀ x ∈ R, x ≠ 0 ∧ B x x = 0)
    (hr : ∀ x ∈ R, ∀ y ∈ R, ∀ c : ZMod p, y = c • x → y = x)
    (hw : ∀ x ∈ R, x ∈ W) :
    R.card * (p-1) ≤ (univ.filter fun x : W => B x x = 0).card := by
  let S := R ×ˢ ((univ : Finset (ZMod p)).erase 0)
  let Z := univ.filter fun x : W => B x x = 0
  let f (a : E × ZMod p) := a.2 • a.1
  have hf : S.card ≤ (Z.image (fun x : W => (x : E))).card := by
    apply card_le_card_of_injOn f
    · intro a ha
      have he := (mem_product.mp ha).1
      refine mem_image.mpr ⟨⟨f a,W.smul_mem a.2 (hw a.1 he)⟩,?_,rfl⟩
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      change B (a.2 • a.1) (a.2 • a.1) = 0
      rw [map_smul,map_smul,LinearMap.smul_apply,(hx _ he).2,smul_zero,smul_zero]
    intro a ha b hb he
    have h₁ := (mem_product.mp ha).1
    have h₂ := (mem_product.mp hb).1
    have h₃ := (mem_erase.mp (mem_product.mp hb).2).1
    have he' : a.2 • a.1 = b.2 • b.1 := he
    have heq : b.1 = a.1 := hr _ h₁ _ h₂ (b.2⁻¹*a.2) (by
      rw [mul_smul,eq_inv_smul_iff₀ h₃]
      exact he'.symm)
    rw [heq] at he'
    exact Prod.ext heq.symm ((smul_left_inj (hx _ h₁).1).mp he')
  have hS : S.card = R.card * (p-1) := by
    rw [show S = _ from rfl,card_product,card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  exact hS.symm.trans_le (hf.trans card_image_le)

lemma per_value (hp : 3 ≤ p) (hs : B.IsSymm) (ha : Skew B A) (h : ¬ Bad B j A)
    {R : Finset E} (hx : ∀ x ∈ R, x ≠ 0 ∧ B x x = 0)
    (hr : ∀ x ∈ R, ∀ y ∈ R, ∀ c : ZMod p, y = c • x → y = x) (c : ZMod p) :
    (R.filter fun x => A x = c • x).card ≤ 3*p^j := by
  let W := Module.End.eigenspace A c
  let S := R.filter fun x => A x = c • x
  have he : S ⊆ R := filter_subset ..
  have hm : ∀ x ∈ S, x ∈ W := fun _ h' => Module.End.mem_eigenspace_iff.mpr (mem_filter.mp h').2
  have hb := scale_count (fun x hx' => hx x (he hx'))
    (fun x hx' y hy' => hr x (he hx') y (he hy')) hm
  have ht : (univ.filter fun x : W => B x x = 0).card ≤ 2*p^(j+1) := by
    rcases eigen_sizes hp hs ha h c with hg|⟨hg,hn⟩
    · have hw := card_filter_le univ (fun x : W => B x x = 0)
      rw [card_univ,Module.card_eq_pow_finrank (K := ZMod p) (V := W),ZMod.card] at hw
      exact (hw.trans (Nat.pow_le_pow_right (by omega) hg)).trans
        (Nat.le_mul_of_pos_left _ (by decide))
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < p)
    rw [mul_assoc,← pow_succ]
    exact (iso_count hp hs hn).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hg))
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < p-1)
  refine (hb.trans ht).trans ?_
  rw [pow_succ]
  calc
    _ = p^j*(2*p) := by ring
    _ ≤ p^j*(3*(p-1)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

theorem spectral : SpectrumBound := by
  intro p _ E _ _ _ _ hp B hs _ hn R hx hr A ha j _ h
  let C := A.charpoly.roots.toFinset
  have hc : C.card ≤ 7 := by
    apply (Multiset.toFinset_card_le _).trans
    exact (Polynomial.card_roots' _).trans_eq (A.charpoly_natDegree.trans hn)
  let F (c : ZMod p) := R.filter fun x => A x = c • x
  have hh : (R.filter fun x => ∃ c : ZMod p, A x = c • x) ⊆ C.biUnion F := by
    intro x hmem
    obtain ⟨he,c,hc'⟩ := mem_filter.mp hmem
    refine mem_biUnion.mpr ⟨c,?_,mem_filter.mpr ⟨he,hc'⟩⟩
    refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mpr ?_)
    exact (Module.End.hasEigenvalue_iff_isRoot_charpoly A c).mp
      (Module.End.hasEigenvalue_of_hasEigenvector
        (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hc',(hx _ he).1⟩))
  refine (card_le_card hh).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (s := C) (fun c _ => per_value hp hs ha h hx hr c)).trans ?_
  rw [sum_const,smul_eq_mul]
  exact (Nat.mul_le_mul_right _ hc).trans_eq (by ring)

end CondensedAnalytic.OperatorIdeals.Geometry

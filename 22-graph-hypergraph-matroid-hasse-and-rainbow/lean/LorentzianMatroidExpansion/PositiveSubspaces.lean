module
public import LorentzianMatroidExpansion.Inertia

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace LorentzianMatroidExpansion

variable {I : Type} [Fintype I] {A : Kernel I}

def PositiveOn (A : Kernel I) (W : Submodule ℝ (Vec I)) : Prop :=
  ∀ x ∈ W, x ≠ 0 → 0 < form A x x

/-- The positive index is at most one, including singular forms. -/
theorem one_iff_subspace (hs : Symm A) :
    OnePos A ↔ ∀ W : Submodule ℝ (Vec I), PositiveOn A W → Module.finrank ℝ W ≤ 1 := by
  constructor
  · intro h W hw
    by_cases he : ∃ x : W, x.val ≠ 0
    · obtain ⟨x,hx⟩ := he
      have ha := hw _ x.property hx
      apply finrank_le_one x
      intro y
      let c := form A y.val x.val / form A x.val x.val
      refine ⟨c, Subtype.ext ?_⟩
      let z := (-c) • x.val + (1 : ℝ) • y.val
      have hz : z ∈ W := W.add_mem (W.smul_mem _ x.property) (W.smul_mem _ y.property)
      have e : form A x.val z = 0 := by
        rw [hs.flip]
        unfold z c
        rw [form_left, neg_mul, div_mul_cancel₀ _ ha.ne', one_mul, neg_add_cancel]
      have hz0 : z = 0 := by
        by_contra hn
        have b := h x.val z ha
        rw [e, zero_pow (by decide : 2 ≠ 0)] at b
        exact (mul_pos ha (hw z hz hn)).not_ge b
      simp only [z,neg_smul,one_smul,neg_add_eq_zero] at hz0
      exact hz0
    · push Not at he
      apply finrank_le_one (0 : W)
      intro y
      exact ⟨0,Subtype.ext (by simpa using (he y).symm)⟩
  intro h
  apply (one_iff_no_plane hs).mpr
  intro x y plane
  let W := Submodule.span ℝ ({x,y} : Set (Vec I))
  have hw : PositiveOn A W := by
    intro z hz hn
    obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hz
    apply plane
    by_contra! bad
    simp [bad.1,bad.2] at hn
  obtain ⟨v,hv⟩ := finrank_le_one_iff.mp (h W hw)
  obtain ⟨a,ha⟩ := hv ⟨x, Submodule.subset_span (by simp)⟩
  obtain ⟨b,hb⟩ := hv ⟨y, Submodule.subset_span (by simp)⟩
  have ea : a • v.val = x := congrArg Subtype.val ha
  have eb : b • v.val = y := congrArg Subtype.val hb
  have hne : a ≠ 0 := by
    intro hz
    have p := plane 1 0 (Or.inl one_ne_zero)
    simp [← ea,hz,form] at p
  have p := plane b (-a) (Or.inr (neg_ne_zero.mpr hne))
  rw [← ea,← eb,smul_smul,smul_smul,mul_comm b a,neg_mul,neg_smul,add_neg_cancel] at p
  simp [form] at p

end LorentzianMatroidExpansion

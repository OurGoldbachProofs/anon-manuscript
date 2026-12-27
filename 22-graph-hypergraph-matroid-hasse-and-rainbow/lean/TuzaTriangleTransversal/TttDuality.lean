import TuzaTriangleTransversal.TttSeparation
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TuzaTriangleTransversal

variable {E : Type} [DecidableEq E]

noncomputable def load (F : Family E) (f : Finset E → ℝ) (e : E) :=
  ∑ t ∈ F, if e ∈ t then f t else 0

def FractionalPacking (F : Family E) (f : Finset E → ℝ) : Prop :=
  (∀ t ∈ F, 0 ≤ f t) ∧ ∀ e, load F f e ≤ 1

def FractionalCover (F : Family E) (g : E → ℝ) : Prop :=
  (∀ e, 0 ≤ g e) ∧ ∀ t ∈ F, 1 ≤ ∑ e ∈ t, g e

def packingValues (F : Family E) : Set ℝ :=
  {x | ∃ f, FractionalPacking F f ∧ ∑ t ∈ F, f t = x}

noncomputable def nuStar (F : Family E) : ℝ := sSup (packingValues F)

variable [Fintype E] {F : Family E} {f : Finset E → ℝ} {g : E → ℝ}

def coverValues (F : Family E) : Set ℝ :=
  {x | ∃ g, FractionalCover F g ∧ ∑ e, g e = x}

noncomputable def tauStar (F : Family E) : ℝ := sInf (coverValues F)

theorem sum_incidence (F : Family E) (f : Finset E → ℝ) (g : E → ℝ) :
    (∑ e, load F f e * g e) = ∑ t ∈ F, f t * ∑ e ∈ t, g e := by
  simp only [load,Finset.sum_mul,ite_mul,zero_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_ite_mem _ _ (fun e => f t * g e),Finset.univ_inter]

theorem weak_duality (hp : FractionalPacking F f) (hc : FractionalCover F g) :
    ∑ t ∈ F, f t ≤ ∑ e, g e := by
  calc
    _ ≤ ∑ t ∈ F, f t * ∑ e ∈ t, g e := Finset.sum_le_sum
      (fun t ht => le_mul_of_one_le_right (hp.1 t ht) (hc.2 t ht))
    _ = _ := (sum_incidence F f g).symm
    _ ≤ _ := Finset.sum_le_sum fun e _ => mul_le_of_le_one_left (hc.1 e) (hp.2 e)

omit [DecidableEq E] in
theorem cover_lower (F : Family E) : 0 ∈ lowerBounds (coverValues F) := by
  rintro _ ⟨g,hg,rfl⟩
  exact Finset.sum_nonneg fun i _ => hg.1 i

omit [DecidableEq E] in
theorem star_le_cover (hc : FractionalCover F g) : tauStar F ≤ ∑ e, g e :=
  csInf_le ⟨0,cover_lower F⟩ ⟨g,hc,rfl⟩

omit [DecidableEq E] in
theorem cover_values_ne (hf : Proper F) : (coverValues F).Nonempty := by
  refine ⟨_,fun _ => 1,⟨fun _ => zero_le_one,?_⟩,rfl⟩
  intro t ht
  simpa using (show (1 : ℝ) ≤ t.card by exact_mod_cast Finset.card_pos.mpr (hf t ht))

omit [DecidableEq E] in
theorem scale_cover (hf : Proper F) (hg : ∀ e, 0 ≤ g e) {t : Finset E}
    (hm : ∀ s ∈ F, ∑ e ∈ t, g e ≤ ∑ e ∈ s, g e) :
    tauStar F * (∑ e ∈ t, g e) ≤ ∑ e, g e := by
  let b := ∑ e ∈ t, g e
  by_cases h : b ≤ 0
  · have hp : 0 ≤ tauStar F := le_csInf (cover_values_ne hf) (cover_lower F)
    exact (mul_nonpos_of_nonneg_of_nonpos hp h).trans (Finset.sum_nonneg fun e _ => hg e)
  have hb := lt_of_not_ge h
  have hc : FractionalCover F (fun e => b⁻¹ * g e) := by
    refine ⟨fun e => mul_nonneg (inv_nonneg.mpr hb.le) (hg e),?_⟩
    intro s hs
    rw [← Finset.mul_sum,← div_eq_inv_mul,le_div_iff₀ hb,one_mul]
    exact hm s hs
  have hd := star_le_cover hc
  rw [← Finset.mul_sum,← div_eq_inv_mul,le_div_iff₀ hb] at hd
  exact hd

theorem dual_optimum (hf : Proper F) : tauStar F ∈ packingValues F := by
  rcases F.eq_empty_or_nonempty with rfl|hF
  · have he : tauStar (∅ : Family E) = 0 := by
      refine le_antisymm ?_ (le_csInf (cover_values_ne hf) (cover_lower _))
      simpa using star_le_cover (F := (∅ : Family E)) (g := fun _ => 0)
        (by simp [FractionalCover])
    exact ⟨fun _ => 0,by simp [FractionalPacking,load],by simp [he]⟩
  let c := tauStar F
  let A := fun t : Finset E => fun e : E => (1 : ℝ) - (if e ∈ t then c else 0)
  have hg : ∀ g : E → ℝ, (∀ e, 0 ≤ g e) → ∃ t ∈ F, 0 ≤ ∑ e, A t e * g e := by
    intro g h
    obtain ⟨t,ht,hm⟩ := Finset.exists_min_image F (fun s => ∑ e ∈ s, g e) hF
    refine ⟨t,ht,?_⟩
    simp only [A,sub_mul,one_mul,ite_mul,zero_mul,Finset.sum_sub_distrib]
    rw [Finset.sum_ite_mem _ _ (fun e => c * g e),Finset.univ_inter,← Finset.mul_sum]
    exact sub_nonneg.mpr (scale_cover hf h hm)
  obtain ⟨w,hw,h₁,h₂⟩ := finite_game F A hg
  have hc : 0 ≤ c := le_csInf (cover_values_ne hf) (cover_lower F)
  refine ⟨fun t => w t * c,⟨fun t ht => mul_nonneg (hw t ht) hc,?_⟩,?_⟩
  · intro e
    have h := h₂ e
    simp only [A,mul_sub,mul_one,mul_ite,mul_zero,Finset.sum_sub_distrib,h₁] at h
    exact sub_nonneg.mp h
  · rw [← Finset.sum_mul,h₁,one_mul]

theorem strong_duality (hf : Proper F) : nuStar F = tauStar F := by
  have hmax : IsGreatest (packingValues F) (tauStar F) := by
    refine ⟨dual_optimum hf,?_⟩
    rintro _ ⟨f,hp,rfl⟩
    apply le_csInf (cover_values_ne hf)
    rintro _ ⟨g,hc,rfl⟩
    exact weak_duality hp hc
  exact hmax.csSup_eq

end TuzaTriangleTransversal

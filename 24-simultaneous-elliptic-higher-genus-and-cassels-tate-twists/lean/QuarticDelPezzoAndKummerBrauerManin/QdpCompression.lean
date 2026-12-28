module
public import QuarticDelPezzoAndKummerBrauerManin.QdpBlockSpace
public import QuarticDelPezzoAndKummerBrauerManin.QdpDual

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

variable {G : Type} [Group G] (A : Action G) (t : Slot)

theorem compress (d : G → Bit) (S : Finset G) :
    ∃ g : G, ∀ a : blocks A t, normRow A g a.val =
      ∑ h ∈ S, d h * normRow A h a.val := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,fun a => by rw [norm_identity A t a, Finset.sum_empty]⟩
  | @insert x S hx ih =>
    obtain ⟨g,hg⟩ := ih
    rcases (show ∀ b : Bit, b = 0 ∨ b = 1 by decide) (d x) with e | e
    · exact ⟨g, fun a => by rw [Finset.sum_insert hx,e,zero_mul,zero_add,hg]⟩
    · exact ⟨x*g, fun a => by
        rw [Finset.sum_insert hx,e,one_mul,norm_product A t x g a,hg]⟩

/-- A single Frobenius character, with no restriction yet on its other projections. -/
theorem norm_syndrome [Fintype G] (y : Word →ₗ[Bit] Bit) :
    (∀ a ∈ code A t, y a = 0) ↔ ∃ g : G, ∀ a : blocks A t, y a.val = normRow A g a.val := by
  classical
  constructor
  · intro h
    obtain ⟨f,hf⟩ := (transpose_image (packageRows A t)
      (y.comp (blocks A t).subtype)).mp (fun a ha => h a.val ((block_mem A t a).mp ha))
    obtain ⟨g,hg⟩ := compress A t (fun i => f (Pi.single i 1)) Finset.univ
    refine ⟨g,fun a => ?_⟩
    rw [hg]
    exact (hf a).trans (dual_coefficients f (packageRows A t a))
  · rintro ⟨g,hg⟩ a ha
    exact (hg ⟨a,code_le_blocks A t ha⟩).trans ((show Admissible A t a from ha).rows g)

theorem norm_conj (g h : G) (a : blocks A t) :
    normRow A (g*h*g⁻¹) a.val = normRow A h a.val := by
  have e := norm_product A t g g⁻¹ a
  rw [mul_inv_cancel,norm_identity A t a] at e
  rw [norm_product A t _ _ a,norm_product A t _ _ a,add_right_comm,← e,zero_add]

end Qdp

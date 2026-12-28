import LabuteMildnessAndTameGaloisSystems.LmtFiniteResolution
import LabuteMildnessAndTameGaloisSystems.LmtFreeNorm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {G : Type} [Group G] {M : Type} [AddCommGroup M] [Module (BinaryRing G) M]

theorem char_two (G : Type) [Group G] : (1 : BinaryRing G) + 1 = 0 := by
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  have t := congrArg (algebraMap (ZMod 2) (BinaryRing G)) h
  rwa [map_add,map_one,map_zero] at t

theorem finite_norm {c : G} (hc : c*c=1) (hne : c ≠ 1)
    (h : FiniteResolution (BinaryRing G) M) : FixedAreNorms (basisElt c) M := by
  induction h with
  | stop M hp => exact projective_norm hc hne M
  | step f hf hp _ ih =>
    exact norm_descent f hf _ (basis_square hc)
      (projective_norm hc hne _) ih (char_two G)

theorem involution_wall {c : G} (hc : c*c=1) (hne : c ≠ 1)
    [Nontrivial M] (hact : ∀ x : M, basisElt c • x = x) :
    ¬ FiniteResolution (BinaryRing G) M := by
  intro h
  obtain ⟨x,hx⟩ := exists_ne (0:M)
  obtain ⟨y,hy⟩ := finite_norm hc hne h x (hact x)
  apply hx
  rw [← hy,hact,← one_smul (BinaryRing G) y,← add_smul,char_two,zero_smul]

end LabuteMildnessAndTameGaloisSystems

end

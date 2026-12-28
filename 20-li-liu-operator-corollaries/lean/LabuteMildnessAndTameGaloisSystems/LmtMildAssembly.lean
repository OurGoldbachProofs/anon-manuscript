import LabuteMildnessAndTameGaloisSystems.LmtWindow
import LabuteMildnessAndTameGaloisSystems.LmtAnick

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {p : ℕ} {S : Finset ℕ} {P : Finset ℕ → PowerSeries ℤ → PowerSeries ℤ → Prop}
variable {M : Finset ℕ → Prop} {H : Finset ℕ → ℕ → Prop}

def CertifiedPresentation (P : Finset ℕ → PowerSeries ℤ → PowerSeries ℤ → Prop)
    (S : Finset ℕ) : Prop :=
  ∃ (A J D K : Type) (_ : Fintype A) (_ : Fintype J) (_ : Fintype D) (_ : Field K)
    (w : A → ℕ) (W : J → List A) (R : System W w D K),
    (∀ a, 0 < w a) ∧ Separated W ∧ P S (denominator w W) (quotientSeries R)

theorem from_presentation (law : LabuteAnickMildCohomologicalDimTwo p P M H)
    (h : TameSupport p S) (cert : CertifiedPresentation P S) :
    M S ∧ HasDimensionTwo (H S) := by
  obtain ⟨A,J,D,K,fa,fj,fd,fk,w,W,R,hw,hs,hp⟩ := cert
  exact law S h _ _ hp (anick_criterion R hs hw)

theorem short_augmentation {D n N : ℕ} {η : ℝ} {C : ℕ → Prop}
    (law : LabuteAnickMildCohomologicalDimTwo p P M H) (h : TameSupport p S)
    (prime : EffectiveGRHChebotarevTame p S D n C) (hη : 0 < η)
    (cap : (4 * Real.log D + 5 / 2 * n + 5)^2 ≤ (N : ℝ)^η)
    (cert : ∀ q, q ∉ S → C q → TameSupport p {q} → CertifiedPresentation P (insert q S)) :
    ∃ q, q ∉ S ∧ ShortWindow N η q ∧ M (insert q S) ∧ HasDimensionTwo (H (insert q S)) := by
  obtain ⟨q,ne,k,hq,b⟩ := short_chebotarev prime hη cap
  exact ⟨q,ne,b,from_presentation law (enlarge_support h hq) (cert q ne k hq)⟩

end LabuteMildnessAndTameGaloisSystems

end

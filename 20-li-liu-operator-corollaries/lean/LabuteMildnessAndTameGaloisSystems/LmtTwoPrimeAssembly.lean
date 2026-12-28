import LabuteMildnessAndTameGaloisSystems.LmtMildAssembly
import LabuteMildnessAndTameGaloisSystems.LmtWeightedFan

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {p : ℕ} {S : Finset ℕ} {P : Finset ℕ → PowerSeries ℤ → PowerSeries ℤ → Prop}
variable {M : Finset ℕ → Prop} {H : Finset ℕ → ℕ → Prop}

theorem fan_transfer {A K : Type} [Fintype A] [DecidableEq A] [Field K] {a b : A}
    (ne : b ≠ a) (law : LabuteAnickMildCohomologicalDimTwo p P M H)
    (h : TameSupport p S)
    (pres : P S (denominator (hubWeight 2)
      (edges (fun i => (fanPair a b i).1) (fun i => (fanPair a b i).2)))
      (quotientSeries (commutingRules K (hubWeight 2) (fun i => (fanPair a b i).1)
        (fun i => (fanPair a b i).2)))) : M S ∧ HasDimensionTwo (H S) :=
  law S h _ _ pres (two_fan_anick ne K _ (hub_positive (by decide)))

theorem short_pair {D n N : ℕ} {η : ℝ} {C : ℕ → Prop}
    (law : LabuteAnickMildCohomologicalDimTwo p P M H) (h : TameSupport p S)
    (prime : EffectiveGRHChebotarevTame p S D n C) (hη : 0 < η)
    (cap : (4 * Real.log D + 5 / 2 * n + 5)^2 ≤ (N : ℝ)^η)
    (nextStep : ∀ q, q ∉ S → C q → TameSupport p {q} → ShortWindow N η q →
      ∃ D' n' C', EffectiveGRHChebotarevTame p (insert q S) D' n' C' ∧
        (4 * Real.log D' + 5 / 2 * n' + 5)^2 ≤ (N : ℝ)^η ∧
        ∀ r, r ∉ insert q S → C' r → TameSupport p {r} →
          CertifiedPresentation P (insert r (insert q S))) :
    ∃ q r, q ∉ S ∧ r ∉ insert q S ∧ ShortWindow N η q ∧ ShortWindow N η r ∧
      M (insert r (insert q S)) ∧ HasDimensionTwo (H (insert r (insert q S))) := by
  obtain ⟨q,ne,k,hq,b⟩ := short_chebotarev prime hη cap
  obtain ⟨d,l,T,a,v,e⟩ := nextStep q ne k hq b
  obtain ⟨r,m,u,f⟩ := short_augmentation law (enlarge_support h hq) a hη v e
  exact ⟨q,r,ne,m,b,u,f⟩

end LabuteMildnessAndTameGaloisSystems

end

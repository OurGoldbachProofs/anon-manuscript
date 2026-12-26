import TwistCompatibility.Genus2.NonSplit.Obstruction
import TwistCompatibility.Genus2.PadicGeneral.Reduction
import TwistCompatibility.Genus2.PadicGeneral.Sextic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TwistCompatibility.Genus2.NonSplit
open Family Module
local notation "F" => ZMod 2

open PadicGeneral Local.Orbit
open TwistCompatibility.Elliptic.Odd (cl)
attribute [local instance] fivePrime

def Realized (a : ℕ) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (_ : p ≠ 2) (r : Fin 5 → ℚ_[p]) (d u : ℚ_[p])
    (Δ : Mat), Function.Injective r ∧ d ≠ 0 ∧ u ≠ 0 ∧ cl u = (0,1) ∧
      Endpoints r d u Δ ∧ Congruent (form a) (J * (1+Δ))

theorem realizes (k : Fin 4) : Realized (labels k) :=
  ⟨5,fivePrime,by decide,curve k,5,2,change k,(checked_roots k).1,by norm_num,by norm_num,
    Reduction.two_nontrivial, actual_endpoints k Reduction.two_nontrivial (by norm_num)⟩

theorem census {a : ℕ} (ha : a ∈ reps) : Realized a ↔ a ∈ nilReps := by
  constructor
  · rintro ⟨p,hp,h,r,d,u,Δ,hr,hd,hn,hu,he,hc⟩
    obtain ⟨hs,rfl⟩ := (PadicGeneral.full_iff h hr hd hu hn Δ).mp he
    obtain ⟨ht,hg⟩ := tag_sound hs
    exact (separate ha (nil_mem.mp ht).1 (hc.trans hg.symm)).symm ▸ ht
  intro h
  obtain ⟨k,hk⟩ := (show ∀ i ∈ nilReps, ∃ j, labels j = i by decide +kernel) a h
  rw [← hk]
  exact realizes k

theorem sextic_exclusion {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {b d u : ℚ_[p]}
    (hp : p ≠ 2) (hr : Function.Injective r) (hb : ∀ i, r i ≠ b)
    (hd : d ≠ 0) (hu : cl u = (0,1)) (hn : u ≠ 0)
    {Δ : Mat} (he : Endpoints (Sextic.finite r b) (Sextic.lead r b d) u Δ)
    {a : ℕ} (ha : a ∈ reps) (hc : Congruent (form a) (J * (1+Δ))) : a ∈ nilReps :=
  (census ha).mp ⟨p,_,hp,_,_,_,_,Sextic.injective hr _,Sextic.leading_ne hb hd,hn,hu,he,hc⟩

theorem rejected :
    reps.filter (fun a => !nilTest a) = [2,3,20,21,40,41,42,43,145,152,366,367] ∧
    (∀ i ∈ reps, Realized i ↔ nilTest i = true) := by
  refine ⟨by decide +kernel, fun i hi => ?_⟩
  rw [census hi, nil_test_spec hi, nil_mem,and_iff_right hi]

theorem nonsplit_census {p : ℕ} [Fact p.Prime] {E I : Type} [Field E]
    [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E] [IsGalois ℚ_[p] E] [Fintype I]
    {f : I → Polynomial ℚ_[p]} {q : Bool} (R : Roots f q E)
    (hn : ¬ R.Split) {S : Set (Fiber 2)} (hs : S ⊆ {s | R.possible s}) (T : Set (Fiber 2)) :
    ∀ i ∈ reps, ¬ Roots.HasLabel S T i := fun i _ => R.no_label hn hs T i

end TwistCompatibility.Genus2.NonSplit

import BostonMarkinMinimalRamificationLifting.BmrJetAxis
import BostonMarkinMinimalRamificationLifting.BmrSemiabelian

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

open scoped commutatorElement

variable {G : Type} [Group G]

theorem jet_strip (f : G →* Jet) {a b z t : G} (h : axes (f (a * z)) (f (b * t)))
    (ha : (f a).x = 0 ∧ (f a).y = 0) (hb : (f b).x = 0 ∧ (f b).y = 0) :
    axes (f z) (f t) := by
  rw [map_mul, map_mul] at h
  change axes (jetMul (f a) (f z)) (jetMul (f b) (f t)) at h
  simpa [axes, jetMul, ha.1, ha.2, hb.1, hb.2] using h

theorem kns_misses_axes (f : G →* Jet) {H : Subgroup G} (k : Kns H) :
    ∀ a ∈ H, ∀ b ∈ H, ¬ axes (f a) (f b) := by
  induction k with
  | base =>
    intro a ha b _ h
    rw [Subgroup.mem_bot.mp ha, map_one] at h
    exact zero_ne_one (α := ZMod 2) h.1
  | step H A B _ _ hn hc cover _ ih =>
    intro u hu v hv h
    have flat : ∀ a ∈ A, (f a).x = 0 ∧ (f a).y = 0 := by
      intro a ha
      have kill : ∀ g ∈ H, ⁅⁅f a, f g⁆, f a⁆ = 1 := by
        intro g hg
        rw [← map_commutatorElement, ← map_commutatorElement,
          commutatorElement_eq_one_iff_mul_comm.mpr (hc _ (hn a ha g hg) _ ha), map_one]
      exact jet_flat _ _ _ h (kill u hu) (kill v hv)
    obtain ⟨a,ha,z,hz,rfl⟩ := cover u hu
    obtain ⟨b,hb,t,ht,rfl⟩ := cover v hv
    exact ih z hz t ht (jet_strip f h (flat a ha) (flat b hb))

theorem jet_nonsemi (f : G →* Jet) (a b : G) (h : axes (f a) (f b)) :
    ¬ Semiabelian G :=
  fun k => kns_misses_axes f k a (Subgroup.mem_top a) b (Subgroup.mem_top b) h

end BostonMarkinMinimalRamificationLifting

end

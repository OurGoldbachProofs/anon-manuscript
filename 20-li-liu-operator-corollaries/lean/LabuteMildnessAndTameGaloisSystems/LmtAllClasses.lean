import LabuteMildnessAndTameGaloisSystems.LmtTwinClass
import LabuteMildnessAndTameGaloisSystems.LmtTwinRank
import LabuteMildnessAndTameGaloisSystems.LmtTwinObstruction
import LabuteMildnessAndTameGaloisSystems.LmtClock
import LabuteMildnessAndTameGaloisSystems.LmtLocalRows

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

theorem tame_family (p c d N : ℕ) [Fact p.Prime] (hc : 3 ≤ c) :
    ∃ m, N < Nat.card (twin p c m d) ∧ IsPGroup p (twin p c m d) ∧
      Group.nilpotencyClass (twin p c m d) = c ∧ ¬ Semiabelian (twin p c m d) ∧
      Group.rank (twin p c m d) = d+2 ∧
      Group.rank (Group.Abelianization (twin p c m d)) = d+2 ∧
      Subgroup.closure (Set.range (inertia p c m (d := d))) = ⊤ ∧
      ∃ q : Places d → ℕ, TameTuple p q ∧ Rows (inertia p c m) (fun _ => 1) q := by
  obtain ⟨m,hm⟩ := twin_unbounded p c d N
  obtain ⟨r,s⟩ := twin_ranks p c m d
  exact ⟨m,hm,twin_primary p c m d,twin_class p c m d hc,twin_not_semi p c m d hc,r,s,
    twin_generates p c m d,tame_local _ p (Fact.out : p.Prime).pos⟩

end LabuteMildnessAndTameGaloisSystems

end

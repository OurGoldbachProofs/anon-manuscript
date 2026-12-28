import LabuteMildnessAndTameGaloisSystems.LmtDoubleBracket
import LabuteMildnessAndTameGaloisSystems.LmtMarkCompatibility
import LabuteMildnessAndTameGaloisSystems.LmtKnsDescent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {p c d m : ℕ}

def directions (p m d : ℕ) (h : 0 < c) :
    twin p c m d →* Multiplicative (ZMod p) × Multiplicative (ZMod p) :=
  ((slopeChar p (by decide : 0 < 3)).comp toShort).prod ((slopeChar p h).comp toLong)

theorem twin_not_semi (p c m d : ℕ) [Fact p.Prime] (hc : 3 ≤ c) :
    ¬ Semiabelian (twin p c m d) := by
  have h : 0 < c := by omega
  let f := directions p m d h
  let e : Multiplicative (ZMod p) := Multiplicative.ofAdd 1
  have ne : (e,(1 : Multiplicative (ZMod p))) ≠ 1 :=
    fun k => one_ne_zero (α := ZMod p) (congrArg (fun z => z.1.toAdd) k)
  intro k
  refine exclude_product f (e,1) (1,e) ne ?_ k (inertia p c m none) (Subgroup.mem_top _)
    (inertia p c m (some none)) (Subgroup.mem_top _) ?_ ?_
  · intro a u v hu hv eu ev
    have es := congrArg toShort ev
    have el := congrArg toLong eu
    rw [map_commutatorElement,map_commutatorElement,map_one] at es el
    apply Prod.ext
    · apply slope_test le_rfl (by decide : 0 < 3) (toShort a) (toShort v) _ (congrArg Prod.fst hv) es
      rw [(coupled h v).2]
      exact congrArg (fun z => z.2.toAdd) hv
    · apply slope_test hc h (toLong a) (toLong u) _ (congrArg Prod.snd hu) el
      rw [(coupled h u).1]
      exact congrArg (fun z => z.1.toAdd) hu
  · change (Multiplicative.ofAdd (reduce p (by decide : 0 < 3) 1), Multiplicative.ofAdd (reduce p h 0)) = _
    rw [map_one,map_zero]
    rfl
  · change (Multiplicative.ofAdd (reduce p (by decide : 0 < 3) 0), Multiplicative.ofAdd (reduce p h 1)) = _
    rw [map_zero,map_one]
    rfl

end LabuteMildnessAndTameGaloisSystems

end

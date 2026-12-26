import GraphMatroidUltimateCore.SingEquiv
import GraphMatroidUltimateCore.FlatSingular
import GraphMatroidUltimateCore.FlatBad
import GraphMatroidUltimateCore.TransCount
import GraphMatroidUltimateCore.ShearRegular

namespace GraphMatroidUltimate
open GraphMatroidFrontier

variable {p : ℕ} [Fact p.Prime]

theorem shearEight (hp : 5 ≤ p) : p^8 ∣ flatCount (p:=p) shearFlag := by
  have ha : flatCount (p:=p) verticalFlag = flatCount (p:=p) horizontalFlag :=
    switchedCounts hp false
  have hb : flatCount (p:=p) verticalFlag = flatCount (p:=p) sumFlag :=
    switchedCounts hp true
  rw [flatSingular hp,← ha,← hb]
  have h := verticalFlag_dvd hp
  exact dvd_add (dvd_add (dvd_add (regularFlag_dvd hp) h) h) h

theorem translationEight (hp : 5 ≤ p) : p^8 ∣ flatCount (p:=p) translationFlag := by
  have h := (translationTotal_sharp hp).1
  rw [← flatTranslation_eq hp] at h
  exact_mod_cast h

theorem flatEight (hp : 5 ≤ p) : p^8 ∣ Nat.card (FlatMap p) := by
  have hg : p^8 ∣ flatGoodCount p := by
    rw [flatPartition hp]
    exact dvd_add (translationEight hp) (dvd_add (shearEight hp) (flatSparseCount hp))
  rw [← Set.ncard_add_ncard_compl {f : FlatMap p | spreadPattern (pattern f)},
    ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact dvd_add hg (flatBad hp)

/-- Every noncommutative group of prime-cube order at primes at least five. -/
theorem oddCubeEight {G : Type*} [Group G] (hp : 5 ≤ p) (n : Nat.card G = p^3)
    (nc : ¬IsMulCommutative G) : p^8 ∣ Total G := by
  let _ := Nat.finite_of_card_ne_zero (α := G) (by rw [n]; positivity)
  obtain ⟨E,v,hx,hy⟩ := cubeWords hp n nc
  rw [byCoords n E hx hy]
  by_cases hv : v = 0
  · subst v
    exact flatEight hp
  · exact carryEight hp v hv

end GraphMatroidUltimate

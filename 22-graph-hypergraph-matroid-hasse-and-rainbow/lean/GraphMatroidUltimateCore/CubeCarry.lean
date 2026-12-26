import GraphMatroidUltimateCore.CubeGroupOrbits
import GraphMatroidUltimateCore.CubeFix

namespace GraphMatroidUltimate
open GraphMatroidFrontier

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
local notation "K" => ZMod p

theorem carryEight (hp : 5 ≤ p) (v : K) (hv : v ≠ 0) :
    p^8 ∣ Nat.card (MapSet (factor 0 v)) :=
  cubeOrbits hp v (cubeFix hp v hv)

theorem cubeWords [Finite G] (hp : 5 ≤ p) (n : Nat.card G = p^3) (nc : ¬IsMulCommutative G) :
    ∃ (E : PairData p G) (v : K), E.x^p = E.Z 0 ∧ E.y^p = E.Z v := by
  obtain ⟨D⟩ := pairExists n nc
  obtain ⟨E,hx⟩ := D.normalize n nc (by omega)
  obtain ⟨v,hy⟩ := E.zsur (smallCenter n nc).1 (powersCentral n nc E.y)
  exact ⟨E,v,by simp [hx,PairData.Z],hy.symm⟩

theorem cubePowerZero [Finite G] (hp : 5 ≤ p) (n : Nat.card G = p^3)
    (E : PairData p G) (hx : E.x^p = E.Z 0) (hy : E.y^p = E.Z 0) (g : G) : g^p = 1 := by
  have all := (E.wordInj.bijective_of_nat_card_le
    (by rw [n]; simp [V,Point]; ring_nf; exact le_rfl)).surjective
  obtain ⟨⟨a,u⟩,rfl⟩ := all g
  let R := cubeStep 0 0 0 a.1 u a
  have eq (x : Point K) : E.word (R x) = E.word (a,u) * E.word x := by
    rw [E.wordMul hx hy]
    congr 1
    simp [R,cubeStep,op,loc,skew,factor,add_comm,add_left_comm,add_assoc]
  have e (r : ℕ) : E.word (R^[r] 0) = E.word (a,u)^r := by
    induction r with
    | zero => simp [PairData.word,PairData.Z]
    | succ r ih => rw [Function.iterate_succ_apply',eq,ih,pow_succ']
  rw [← e]
  unfold R
  rw [cubeIterate hp]
  simp [PairData.word,PairData.Z]

theorem oddCubeCarryEight (hp : 5 ≤ p) (n : Nat.card G = p^3) (nc : ¬IsMulCommutative G)
    (large : ∃ g : G, g^p ≠ 1) : p^8 ∣ Total G := by
  let _ := Nat.finite_of_card_ne_zero (α := G) (by rw [n]; positivity)
  obtain ⟨E,v,hx,hy⟩ := cubeWords hp n nc
  rw [byCoords n E hx hy]
  exact carryEight hp v (by
    rintro rfl
    obtain ⟨g,hg⟩ := large
    exact hg (cubePowerZero hp n E hx hy g))

end GraphMatroidUltimate

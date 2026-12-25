import GraphMatroidFrontierCore.Coordinates
namespace GraphMatroidFrontier
variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

theorem equivariantFactor (v : K) (hp : 3 ≤ p)
    (assoc : ∀ a b c, factor 0 v a b + factor 0 v (a+b) c =
      factor 0 v b c + factor 0 v a (b+c)) : Compatible (factor 0 v) := by
  rintro ⟨r,a,b⟩
  let k := factor 0 v
  let m := fun x : V K => r*x.2^2/2
  have he (x y : V K) : m x+m y+k (skew r x) (skew r y) = k x y + m (x+y) := by
    have hn := twoUnit hp
    simp [k,factor,skew,m]
    field_simp
    ring
  refine ⟨fun x => m x+k a (skew r x), fun y => m y + k (skew r y) b,
    fun z => m z+k a (skew r z)+k (a+skew r z) b,fun x y => ?_⟩
  change m x+k a (skew r x) + (m y+k (skew r y) b) +
    k (skew r x+a) (skew r y+b) = k x y+(m (x+y)+k a (skew r (x+y))+k (a+skew r (x+y)) b)
  have hh (u w : V K) :
      k a u + k w b + k (a+u) (w+b) = k u w + k a (u+w) + k (a+(u+w)) b := by
    unfold k
    rw [← assoc,add_assoc,← assoc,add_assoc a u w]
    abel
  rw [add_comm (skew r x) a,show skew r (x+y) = skew r x + skew r y by ext <;> simp [skew]; ring]
  linear_combination hh (skew r x) (skew r y) + he x y

theorem oddCube {G : Type*} [Group G] [Finite G] (n : Nat.card G = p^3)
    (nc : ¬IsMulCommutative G) (hp : 3 ≤ p) : p^7 ∣ Total G := by
  obtain ⟨D⟩ := pairExists n nc
  obtain ⟨E,hx⟩ := D.normalize n nc hp
  obtain ⟨v,hy⟩ := E.zsur (smallCenter n nc).1 (powersCentral n nc E.y)
  have h : E.x^p = E.Z 0 := by simp [hx,PairData.Z]
  rw [byCoords n E h hy.symm]
  apply seventh hp
  apply equivariantFactor v hp
  intro a b c
  let k := factor 0 v
  have hs : op k (op k (a,0) (b,0)) (c,0) = op k (a,0) (op k (b,0) (c,0)) := by
    apply E.wordInj
    simp only [k,← E.wordMul h hy.symm,mul_assoc]
  simpa [op,k] using congrArg Prod.snd hs

end GraphMatroidFrontier

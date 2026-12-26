import GraphMatroidUltimateCore.FlatProjection

namespace GraphMatroidUltimate
open GraphMatroidFrontier Function
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p
variable {f : FlatMap p} {i j : CubeKey (ZMod p)}


theorem flatSpreadTurn (hp : 5 ≤ p) (hf : spreadPattern (pattern f)) (i : CubeKey K) :
    spreadPattern (pattern (cubeTurn hp 0 i f)) := by
  intro d hd
  let e : V K := (d.1,d.1*i.h+d.2)
  have he : e ≠ 0 := by
    intro h
    have a : d.1 = 0 := congrArg Prod.fst h
    have b : d.1*i.h+d.2 = 0 := congrArg Prod.snd h
    exact hd (Prod.ext a (by simpa [a] using b))
  have ha (x y z : V K) (h : dot e y ≠ dot e z) :
      dot d (loc i.h x y) ≠ dot d (loc i.h x z) := by
    intro k
    apply h
    simp only [dot,loc,skew,Prod.fst_add,Prod.snd_add,e] at k ⊢
    linear_combination k
  have ht (x y : V K) (h : pattern f x y) :
      pattern (cubeTurn hp 0 i f) (loc i.h i.a x) (loc i.h i.b y) :=
    (congrFun (congrFun (cubeTurnPattern hp 0 i f) x) y).mpr h
  obtain ⟨⟨x,y,z,hxy,hxz,h1⟩,⟨r,s,t,hsr,htr,h2⟩,⟨a,b,c,hb,hc,h3⟩⟩ := hf e he
  refine ⟨⟨_,_,_,ht x y hxy,ht x z hxz,ha _ _ _ h1⟩,
    ⟨_,_,_,ht s r hsr,ht t r htr,ha _ _ _ h2⟩,?_⟩
  have eq (u : V K) : loc i.h (i.a+i.b) a - loc i.h i.a u = loc i.h i.b (a-u) := by
    simp [loc,skew,Prod.ext_iff]
    constructor <;> ring
  exact ⟨loc i.h (i.a+i.b) a,loc i.h i.a b,loc i.h i.a c,
    by rw [eq]; exact ht _ _ hb,by rw [eq]; exact ht _ _ hc,ha _ _ _ h3⟩

def flatMoves (hp : 5 ≤ p) : Moves (CubeKey K) (FlatMap p) where
  act := cubeTurn hp 0
  unit f := ⟨cubeId K,cubeTurnUnit hp 0 f⟩
  rebase i := ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (cubeJoinRight 0 i)),
    fun j => cubeTurnJoin hp 0 j i⟩

theorem flatMass (hp : 5 ≤ p) (f : FlatMap p) :
    p^9 = Nat.card ((flatMoves hp).block f) * Nat.card (FlatStab f) := by
  rw [← cubeKeyCard]
  let g : CubeKey K → (flatMoves hp).block f := fun i => ⟨cubeTurn hp 0 i f,i,rfl⟩
  apply cardFibers g
  rintro ⟨_,i,rfl⟩
  symm
  apply sameSize (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (cubeJoinLeft 0 i)))
  intro j
  rw [Subtype.ext_iff]
  change flatStable f j ↔ cubeTurn hp 0 (cubeJoin 0 i j) f = cubeTurn hp 0 i f
  rw [cubeTurnJoin,(cubeTurnInjective hp 0 i).eq_iff,flatStableTurn hp]

theorem flatMassTurn (hp : 5 ≤ p) (f : FlatMap p) (i : CubeKey K) :
    Nat.card (FlatStab (cubeTurn hp 0 i f)) = Nat.card (FlatStab f) := by
  have h := flatMass hp ((flatMoves hp).act i f)
  rw [(flatMoves hp).eqBlock] at h
  have ne : Nat.card ((flatMoves hp).block f) ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at h
    exact (pow_ne_zero 9 (show p ≠ 0 by omega)) h
  exact mul_left_cancel₀ ne (h.symm.trans (flatMass hp f))

theorem flatSmallBlock (hp : 5 ≤ p) (h : Nat.card (FlatStab f) ≤ p) :
    p^8 ∣ Nat.card ((flatMoves hp).block f) := by
  have hm := flatMass hp f
  obtain ⟨k,_,e⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp
    (show Nat.card ((flatMoves hp).block f) ∣ p^9 from ⟨_,hm⟩)
  have b := le_trans (le_of_eq hm) (Nat.mul_le_mul_left _ h)
  rw [e,← pow_succ] at b
  have le := (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp b
  rw [e]
  exact pow_dvd_pow p (by omega)

def flatSparse (f : FlatMap p) : Prop := spreadPattern (pattern f) ∧ Nat.card (FlatStab f) ≤ p

theorem flatSparseTurn (hp : 5 ≤ p) (i : CubeKey K) (f : FlatMap p) :
    flatSparse (cubeTurn hp 0 i f) ↔ flatSparse f := by
  unfold flatSparse
  rw [flatMassTurn hp]
  refine and_congr_left fun _ => ⟨?_,fun h => flatSpreadTurn hp h i⟩
  intro hf
  have h := flatSpreadTurn hp hf (flatInv i)
  rwa [← cubeTurnJoin,flatInvJoin,cubeTurnUnit] at h

theorem flatSparseCount (hp : 5 ≤ p) : p^8 ∣ Nat.card {f : FlatMap p // flatSparse f} := by
  let X := {f : FlatMap p // flatSparse f}
  let val : X → FlatMap p := Subtype.val
  apply (flatMoves hp).byBlocks val
  · intro i f
    symm
    let e := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (cubeTurnInjective hp 0 i))
    apply sameSize (e.subtypeEquiv (fun x => (flatSparseTurn hp i x).symm))
    intro x
    exact (cubeTurnInjective hp 0 i).eq_iff.symm
  · intro f
    by_cases h : flatSparse f
    · exact dvd_mul_of_dvd_left (flatSmallBlock hp h.2) _
    · have : IsEmpty {x : X // val x = f} := ⟨fun x =>
        h (by rw [← x.property]; exact x.val.property)⟩
      simp

end
end GraphMatroidUltimate

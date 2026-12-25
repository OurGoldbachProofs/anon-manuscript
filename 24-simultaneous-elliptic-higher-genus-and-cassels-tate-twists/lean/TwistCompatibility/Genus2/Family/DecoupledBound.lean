import TwistCompatibility.Genus2.Family.DecoupledLocal
import TwistCompatibility.Genus2.Family.DecoupledRank
import TwistCompatibility.Genus2.Family.PrimeCensus

noncomputable section
namespace TwistCompatibility.Genus2.Curves.CurveF.Decoupled

def oldIndex (k : Key) : Fin 64 := ⟨index k,(index_key k).1⟩

theorem minimum :
    IsLeast (Set.range fun zi : Fin 64 × Fin 2 => updated zi.1 zi.2) 2 := by
  constructor
  · obtain ⟨k,hk⟩ := descent.minimum.1
    refine ⟨(oldIndex k,1),?_⟩
    change updated (oldIndex k) 1 = 2
    rw [exact_shift]
    change reduced model charts (index k) + 0 = 2
    exact hk
  · rintro _ ⟨⟨z,i⟩,rfl⟩
    change 2 ≤ updated z i
    rw [exact_shift]
    have h : 2 ≤ reduced model charts z.val := descent.minimum.2
      ⟨unpack z.val, by dsimp only; rw [key_index _ z.isLt]⟩
    omega

theorem table_shift (i : Fin 2) :
    (List.finRange 64).map (fun z => updated z i) =
      values.map (fun n => n + (4 - 4*i.val)) := by
  rw [←descent.ranks, ←show (List.finRange 64).map Fin.val = List.range 64 by decide +kernel,
     List.map_map, List.map_map]
  exact List.map_congr_left fun z _ => exact_shift z i

def census128 :=
  ((List.finRange 64).map fun z => updated z 0) ++
  ((List.finRange 64).map fun z => updated z 1)

theorem distribution :
    census128.length = 128 ∧
    ([2,4,6,8,10,12].map fun n => census128.count n) = [24,28,34,30,10,2] := by
  rw [census128, table_shift, table_shift]
  decide +kernel

theorem exceptional :
    oldList extended table = [7,8,8,7,8,6,7,6,4,4] := by
  have h := exceptional_check.1
  simp only [List.all_eq_true,Bool.and_eq_true] at h
  change oldList extended table = exceptionalList
  rw [← exceptional_check.2,oldList,exceptions,List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro p hp
  simp [whole_eq (h p hp).1,whole_eq (h p hp).2]

/-- The local character of the same signed prime selects the last graph.
If that prime is 193 itself, the full system includes its now unramified place. -/
def sAlg (d : ℤ) : ℕ :=
  let t := CurveH.squarefreePart d
  if t.natAbs ∈ 2 :: extended.old then unreduced extended table t - 4
  else if t.natAbs.Prime then updated (oldIndex (newKey t)) (CurveH.symbol 193 t)
  else AddedPlace.dimension extended table t - 4

theorem prime_value {d : ℤ} (hp : d.natAbs.Prime) :
    sAlg d = if d.natAbs ∈ 2 :: extended.old then unreduced extended table d - 4
      else updated (oldIndex (newKey d)) (CurveH.symbol 193 d) := by
  simp [sAlg,CurveH.squarefreePart,Int.squarefree_natAbs.mp hp.prime.squarefree,hp]

theorem fresh {d : ℤ} (hp : d.natAbs.Prime) (hn : d.natAbs ∉ 2 :: extended.old) :
    sAlg d = CurveF.sAlg d + (4 - 4*(CurveH.symbol 193 d).val) := by
  have ho : d.natAbs ∉ 2 :: model.old := fun h => hn (List.mem_append_left [193] h)
  rw [prime_value hp,ite_eq_right hn,exact_shift,new_prime_value hp ho]
  rfl

theorem signed_prime {d : ℤ} (hp : d.natAbs.Prime) : 2 ≤ sAlg d := by
  rw [prime_value hp]
  split
  · rename_i he
    have hm := SignedPrimes.at_old (l := table) he
    rw [exceptional] at hm
    exact of_decide_eq_true (List.all_eq_true.mp
      (show [7,8,8,7,8,6,7,6,4,4].all (fun n : ℕ => decide (2 ≤ n)) = true by decide) _ hm)
  · exact minimum.2 ⟨(_, _),rfl⟩

theorem every_prime (q : ℕ) (hp : q.Prime) : 2 ≤ sAlg q ∧ 2 ≤ sAlg (-(q:ℤ)) :=
  ⟨signed_prime (by simpa), signed_prime (by simpa)⟩

theorem attained : sAlg 5 = 2 := by
  have h5 : (5:ℤ).natAbs.Prime := by decide
  have hk : index (newKey 5) = 28 := by
    have h := SignedPrimes.unit_eq (by decide : Nat.Prime 3) (by decide) h5 (by decide)
    have ha := SignedPrimes.unit_eq (by decide : Nat.Prime 7) (by decide) h5 (by decide)
    have hb := SignedPrimes.unit_eq (by decide : Nat.Prime 31) (by decide) h5 (by decide)
    change (CurveH.realIndex 5).val + 2*(CurveH.twoIndex 5).val +
      8*(CurveH.symbol 3 5).val + 16*(CurveH.symbol 7 5).val + 32*(CurveH.symbol 31 5).val = 28
    rw [←h,←ha,←hb]
    decide +kernel
  have hn := SignedPrimes.unit_eq prime (by decide) h5 (by decide)
  rw [fresh h5 (by decide),new_prime_value h5 (by decide),hk,←hn,
    reduced_eq verified (by decide)]
  decide +kernel

end TwistCompatibility.Genus2.Curves.CurveF.Decoupled

import TwistCompatibility.Genus2.Family.ExtensionLocal
import TwistCompatibility.Genus2.Family.ExtensionLabels

noncomputable section
namespace TwistCompatibility.Genus2.Curves.CurveF.Triple

open TwistCompatibility.Genus2.Curves.Pullback SignedPrimes

def localValue (z : ℕ) := nullity 24 (binaryRows curve table z)

theorem ranks :
    (List.range 128).map localValue = binaryValues := by
  rw [←census_check.2]
  change (List.range 128).map localValue = (List.range 128).map (excess curve table)
  apply List.map_congr_left
  intro z hz
  have hb := bounded_spec.mp (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp census_check.1 z hz)).2
  exact (nullity_eq 24 _ hb).symm

theorem frequencies :
    binaryValues.length = 128 ∧ binaryValues.all (· ≥ 2) = true ∧
    ([2,4,6,8].map fun k => binaryValues.count k) = [42,70,14,2] := by decide +kernel

theorem old : oldList curve table = [4,3,3,4,2,4,3,4,4,4] := by
  have h := old_check.1
  simp only [List.all_eq_true,Bool.and_eq_true] at h
  rw [← old_check.2,oldList,exceptions,List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro p hp
  simp [whole_eq (h p hp).1,whole_eq (h p hp).2]

def primeIndex (d : ℤ) := index (newKey d) + 64*(CurveH.symbol 47 d).val

def sAlg (d : ℤ) : ℕ :=
  let t := CurveH.squarefreePart d
  if t.natAbs ∈ 2 :: curve.old then unreduced curve table t - 4
  else if t.natAbs.Prime then localValue (primeIndex t)
  else AddedPlace.dimension curve table t - 4

theorem prime_value {d : ℤ} (hp : d.natAbs.Prime) :
    sAlg d = if d.natAbs ∈ 2 :: curve.old then unreduced curve table d - 4
      else localValue (primeIndex d) := by
  simp [sAlg,CurveH.squarefreePart,Int.squarefree_natAbs.mp hp.prime.squarefree,hp]

theorem lookup (k : Key) (i : Fin 2) :
    address curve.active (index k + 64*i.val) = digits k ++ [i.val] := by
  revert k i
  decide +kernel

theorem signature_eq {d : ℤ} (hp : d.natAbs.Prime) (hn : d.natAbs ∉ 2 :: curve.old) :
    address curve.active (primeIndex d) = (places curve.active).map (fun p => scalar p d) ∧
    code d = primeIndex d := by
  have ho : d.natAbs ∉ [2,3,7,31] := fun h => hn (List.mem_append_left [47] h)
  have h47 : d.natAbs ≠ 47 := fun h => hn (h ▸ (by decide : 47 ∈ 2 :: curve.old))
  constructor
  · unfold primeIndex newKey
    rw [lookup,digits_eq (by decide) (by decide) (by decide) (by decide) hp ho,
      ←symbol_eq (by decide : Nat.Prime 47) (by decide) hp h47]
    rfl
  · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ho
    rw [code,SignedPrimes.code,
      unit_eq (by decide : Nat.Prime 3) (by decide) hp ho.2.1,
      unit_eq (by decide : Nat.Prime 7) (by decide) hp ho.2.2.1,
      unit_eq (by decide : Nat.Prime 31) (by decide) hp ho.2.2.2,
      unit_eq (by decide : Nat.Prime 47) (by decide) hp h47]
    rfl

theorem deleted {d : ℤ} (hp : d.natAbs.Prime) (hn : d.natAbs ∉ 2 :: curve.old) :
    Deleted curve table sAlg d := by
  have he := (signature_eq hp hn).1
  refine ⟨Fresh.valuation_bijective supported hp hn,retained exact_model he,?_⟩
  rw [prime_value hp,ite_eq_right hn,localValue,row_eq curve table d _ he]
  rfl

theorem realized :
    samples.map primeIndex = List.range 128 ∧ samples.map sAlg = binaryValues := by
  have h : samples.map primeIndex = List.range 128 := by
    rw [←certified.2]
    apply List.map_congr_left
    intro d hd
    obtain ⟨hp,hn⟩ := sample_prime d hd
    exact (signature_eq hp hn).2.symm
  refine ⟨h,?_⟩
  rw [←ranks,←h,List.map_map]
  apply List.map_congr_left
  intro d hd
  obtain ⟨hp,hn⟩ := sample_prime d hd
  rw [prime_value hp,ite_eq_right hn]
  rfl

theorem fresh_distribution :
    (samples.map sAlg).length = 128 ∧
    ([2,4,6,8].map fun k => (samples.map sAlg).count k) = [42,70,14,2] := by
  rw [realized.2]
  exact ⟨frequencies.1,frequencies.2.2⟩

theorem exceptional :
    exceptionalValues curve sAlg = [4,3,3,4,2,4,3,4,4,4] := by
  rw [←old]
  apply SignedPrimes.exceptional_eq supported
  intro d hp hn
  rw [prime_value hp,ite_eq_left hn]

theorem signed_prime {d : ℤ} (hp : d.natAbs.Prime) : 2 ≤ sAlg d := by
  rw [prime_value hp]
  split
  · rename_i he
    have hm := at_old (l := table) he
    rw [old] at hm
    exact of_decide_eq_true (List.all_eq_true.mp
      (show [4,3,3,4,2,4,3,4,4,4].all (fun n : ℕ => decide (2 ≤ n)) = true by decide) _ hm)
  · have h : primeIndex d < 128 := by
      have h1 := (index_key (newKey d)).1
      have h2 := (CurveH.symbol 47 d).isLt
      unfold primeIndex
      omega
    have hm : localValue (primeIndex d) ∈ binaryValues := by
      rw [←ranks]
      exact List.mem_map_of_mem (List.mem_range.mpr h)
    exact of_decide_eq_true (List.all_eq_true.mp frequencies.2.1 _ hm)

theorem minimum : IsLeast (attainedValues sAlg) 2 := by
  constructor
  · have h : 2 ∈ binaryValues := by decide
    rw [←realized.2] at h
    obtain ⟨d,hd,he⟩ := List.mem_map.mp h
    exact ⟨d,(sample_prime d hd).1,he⟩
  · rintro _ ⟨d,hp,rfl⟩
    exact signed_prime hp

theorem two_new_primes : sAlg (5*17) = 0 := by
  have hs : Squarefree (5*17 : ℤ) :=
    Int.squarefree_natAbs.mp ((Nat.squarefree_iff_nodup_primeFactorsList
      (by decide : (5*17 : ℤ).natAbs ≠ 0)).mpr (by decide +kernel))
  have hn : (5*17 : ℤ).natAbs ∉ 2 :: curve.old := by decide
  have hp : ¬ (5*17 : ℤ).natAbs.Prime := by decide
  simp only [sAlg,CurveH.squarefreePart,hs,hn,hp,↓reduceIte,two_new.2,Nat.sub_self]

end TwistCompatibility.Genus2.Curves.CurveF.Triple

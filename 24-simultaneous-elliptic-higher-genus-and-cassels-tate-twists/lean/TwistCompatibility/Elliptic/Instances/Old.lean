import TwistCompatibility.Elliptic.Instances.Integer

noncomputable section
namespace TwistCompatibility.Elliptic.Descent
open Module
open TwistCompatibility.Genus2.Curves (matrix)

def signed (q : ℕ) (neg : Bool) : ℤ := if neg then -(q : ℤ) else q

theorem signed_abs (q : ℕ) (neg : Bool) : (signed q neg).natAbs = q := by
  cases neg <;> simp [signed]

def unitInput (c : Curve) (d : ℤ) : Prop :=
  d % 2 = 1 ∧ ∀ p ∈ c.ps, p.Prime ∧ p ≠ 2 ∧ d.gcd p = 1

theorem actual_bit {c : Curve} {d : ℤ} (h : unitInput c d) (i : Fin c.ps.length)
    [Fact c.ps[i.val].Prime] :
    (word d c.ps).testBit i.val = true ↔ legendreSym c.ps[i.val] d = -1 := by
  have hs := (h.2 _ (List.getElem_mem i.isLt)).2.2
  rw [word_bit d c.ps _ i.isLt,decide_eq_true_eq,jacobiSym.legendreSym.to_jacobiSym]
  rcases jacobiSym.eq_one_or_neg_one hs with hp|hp <;> simp [hp]

theorem star_primes :
    ∀ c ∈ [starA,starB], ∀ p ∈ c.ps, Nat.Prime p ∧ p ≠ 2 ∧ p ∈ oldPrimes := by
  obtain ⟨_,_,_,_,_,_,_,_,a,b,_,c,_,_,d,_,e,f⟩ := prime_factors
  intro C h p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · change p ∈ [17,137,937,1091137] at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> exact ⟨by assumption,by decide,by decide⟩
  · change p ∈ [17,137,937,41,17458183] at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by assumption,by decide,by decide⟩

theorem new_star_units {q : ℕ} (hq : q.Prime) (hn : q ∉ oldPrimes) (b : Bool)
    {c : Curve} (hc : c ∈ [starA,starB]) : unitInput c (signed q b) := by
  have h2 : q ≠ 2 := fun he => hn (he ▸ (by simp [oldPrimes] : 2 ∈ oldPrimes))
  have ho := Nat.odd_iff.mp (hq.odd_of_ne_two h2)
  constructor
  · cases b <;> simp [signed] <;> omega
  intro p hp
  obtain ⟨hpr,hne,hm⟩ := star_primes _ hc _ hp
  refine ⟨hpr,hne,?_⟩
  rw [Int.gcd_eq_natAbs,signed_abs,Int.natAbs_natCast]
  exact (Nat.coprime_primes hq hpr).mpr (fun e => hn (e ▸ hm))

def fullNullity (c : Curve) :=
  finrank F (LinearMap.ker (matrix (dim c) (fullRows c)).mulVecLin)

def starScore (c : Curve) (q : ℕ) (b : Bool) : ℕ :=
  if q ∈ oldPrimes then fullNullity (twist c q b) - 2 else oldNullity c (signed q b)

theorem exceptional_eq {q : ℕ} (hq : q ∈ oldPrimes) (b : Bool) {c : Curve}
    (hc : c ∈ [starA,starB]) :
    2 ≤ fullNullity (twist c q b) ∧ starScore c q b = exceptional c q b := by
  have ht := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp old_rows q hq)
    b (by cases b <;> simp)) c hc
  rw [starScore,ite_eq_left hq,exceptional,old_score_eq ht]
  refine ⟨?_,rfl⟩
  simp only [fullCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ht
  rw [fullNullity,← TwistCompatibility.Genus2.Curves.nullity_eq _ _ ht.1.2]
  exact Nat.le_sub_of_add_le' ht.2

theorem exceptional_scores :
    oldPrimes.map (fun q => ((starScore starA q false,starScore starB q false),
      (starScore starA q true,starScore starB q true))) =
    [((7,2),(7,2)),((6,1),(6,1)),((3,6),(3,6)),((6,1),(6,1)),((6,1),(6,1)),
      ((8,3),(8,3)),((8,1),(8,0))] := by
  rw [← old_scores]
  apply List.map_congr_left
  intro q hq
  simp only [exceptionalPair,(exceptional_eq hq false (c := starA) (by simp)).2,
    (exceptional_eq hq false (c := starB) (by simp)).2,(exceptional_eq hq true (c := starA)
      (by simp)).2,(exceptional_eq hq true (c := starB) (by simp)).2]

theorem old_all {q : ℕ} (hq : q ∈ oldPrimes) (b : Bool) :
    2 ≤ max (starScore starA q b) (starScore starB q b) := by
  have hx := List.mem_map_of_mem
    (f := fun q => ((starScore starA q false,starScore starB q false),
      (starScore starA q true,starScore starB q true))) hq
  rw [exceptional_scores] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false, Prod.mk.injEq] at hx
  cases b <;> omega

/-- The split at the old support includes two and all the other
exceptional primes. Each branch uses its own descent coordinates. -/
theorem star_all_primes {q : ℕ} (hq : q.Prime) (b : Bool) :
    (q ∉ oldPrimes → unitInput starA (signed q b) ∧ unitInput starB (signed q b)) ∧
    2 ≤ max (starScore starA q b) (starScore starB q b) := by
  refine ⟨fun hn => ⟨new_star_units hq hn b (by simp),new_star_units hq hn b (by simp)⟩,?_⟩
  by_cases hq' : q ∈ oldPrimes
  · exact old_all hq' b
  rw [starScore,starScore,ite_eq_right hq',ite_eq_right hq']
  exact (shared_bound _).2.2

end TwistCompatibility.Elliptic.Descent

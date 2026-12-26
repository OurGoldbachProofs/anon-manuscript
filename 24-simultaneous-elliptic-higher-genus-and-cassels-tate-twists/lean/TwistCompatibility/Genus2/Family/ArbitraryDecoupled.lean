import TwistCompatibility.Genus2.Family.ArbitraryRank
import TwistCompatibility.Elliptic.Redei.Primes

noncomputable section
namespace TwistCompatibility.Genus2.Curves.CurveF.Many
open TwistCompatibility.Genus2.Curves.Pullback
open TwistCompatibility.Elliptic (Bit Label)

variable {ps : List ℕ} {p : ℕ} {d : ℤ}

def sign (d : ℤ) : ℤ := if d < 0 then -1 else 1

/-- For a repeated prime cancel its square and remove its place. -/
def sAlg (ps : List ℕ) (d : ℤ) :=
  if d.natAbs ∈ ps then
    let ts := ps.erase d.natAbs
    nullity (width ts) (equations ts (sign d)) - 4
  else
    nullity (width ps) (equations ps d) - if d.natAbs ∈ 2 :: model.old then 4 else 0

theorem cancellation (hp : d.natAbs ∈ ps) :
    (extend ps).lead * d =
      (d.natAbs:ℤ)^2 * (extend (ps.erase d.natAbs)).lead * sign d := by
  have he : d = (d.natAbs:ℤ) * sign d := by
    unfold sign
    split
    · rename_i h
      simp [abs_of_neg h]
    · rename_i h
      simp [abs_of_nonneg (not_lt.mp h)]
  simp only [extend]
  conv_lhs => arg 1; arg 2; rw [← List.prod_erase hp,Nat.cast_mul]
  conv_lhs => arg 2; rw [he]
  ring

theorem unshared (hs : Admissible ps) (hd : d.natAbs.Prime) (hn : d.natAbs ∉ ps) :
    sAlg ps d = CurveF.sAlg d + extra ps d := by
  rw [sAlg,ite_eq_right hn]
  by_cases he : d.natAbs ∈ 2 :: model.old
  · obtain ⟨hb,h₄⟩ := bounded_exception (List.mem_cons_of_mem 1 he)
    rw [ite_eq_left he,(exact_shift hs hb).2,CurveF.sAlg,SignedPrimes.prime_eq _ _ _ hd,
      SignedPrimes.signed,ite_eq_left he]
    omega
  rw [ite_eq_right he,Nat.sub_zero,(exact_shift hs (bounded_fresh hd he)).2,
    (SignedPrimes.F hd he).2.2]
  rfl

theorem all_zero {ts : List ℕ} (h : ∀ q ∈ ts, CurveH.symbol q d = 1) :
    extra ts d = 0 := by
  apply List.sum_eq_zero
  intro n hn
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hn
  rw [h q hq]
  rfl

theorem old_contribution (hs : Admissible ps) (hd : d.natAbs ∈ 1 :: 2 :: model.old) :
    extra ps d = 4*ps.length := by
  have h (p : ℕ) (hp : p ∈ ps) : CurveH.symbol p d = 0 := by
    have g := hs.good p hp
    have hu : jacobiSym d.natAbs p = 1 := by
      rcases List.mem_cons.mp hd with he|he
      · simp [he]
      · apply g.2.2
        apply List.mem_cons_of_mem
        exact List.mem_map_of_mem (f := Nat.cast) he
    have hn := g.2.2 (-1) (by decide)
    have he : jacobiSym d p = 1 := by
      rcases Int.natAbs_eq_iff.mp (show d.natAbs = d.natAbs from rfl) with e|e
      · rw [e]; exact hu
      · rw [e,← neg_one_mul,jacobiSym.mul_left,hn,hu,one_mul]
    simp [CurveH.symbol,he]
  have hm : (ps.map fun p => contribution (CurveH.symbol p d)) = ps.map fun _ => 4 := by
    apply List.map_congr_left
    intro p hp
    rw [h p hp]
    rfl
  rw [extra,hm]
  simp [mul_comm]

theorem old_exception (hs : Admissible ps) (he : d.natAbs ∈ 2 :: model.old) :
    sAlg ps d = CurveF.sAlg d + 4*ps.length := by
  have hd := Fresh.support.2.1.2.1 _ he
  have hn : d.natAbs ∉ ps :=
    fun h => (hs.good _ h).not_old (List.mem_cons_of_mem _ he)
  rw [unshared hs hd hn,old_contribution hs (List.mem_cons_of_mem 1 he)]

theorem unit_sign : (sign d).natAbs ∈ 1 :: 2 :: model.old := by
  unfold sign
  split <;> decide

theorem repeated (hs : Admissible ps) (hp : d.natAbs ∈ ps) :
    sAlg ps d = 4 + extra (ps.erase d.natAbs) (sign d) := by
  have he : unreduced model charts (sign d) = 8 := by
    unfold sign
    split
    · exact signed_units.2
    exact signed_units.1
  rw [sAlg,ite_eq_left hp]
  dsimp only
  rw [(exact_shift (hs.sub List.erase_sublist) (bounded_exception unit_sign).1).2,he]
  omega

theorem repeated_min (hs : Admissible ps) (hp : d.natAbs ∈ ps)
    (h : ∀ q ∈ ps.erase d.natAbs, CurveH.symbol q (sign d) = 1) :
    sAlg ps d = 4 := by rw [repeated hs hp,all_zero h]

theorem repeated_exact (hs : Admissible ps) (hp : d.natAbs ∈ ps) :
    sAlg ps d = 4*ps.length := by
  rw [repeated hs hp,old_contribution (hs.sub List.erase_sublist) unit_sign,
    List.length_erase_of_mem hp]
  have : ps.length ≠ 0 := by intro e; simp [List.eq_nil_of_length_eq_zero e] at hp
  omega

theorem signed_prime (hs : Admissible ps) (hp : d.natAbs.Prime) : 2 ≤ sAlg ps d := by
  by_cases he : d.natAbs ∈ ps
  · rw [repeated hs he]
    omega
  have ho : 2 ≤ CurveF.sAlg d := SignedPrimes.minima.2.1.2 ⟨d,hp,rfl⟩
  rw [unshared hs hp he]
  omega

theorem every_prime (hs : Admissible ps) (hp : p.Prime) :
    2 ≤ sAlg ps p ∧ 2 ≤ sAlg ps (-(p:ℤ)) :=
  ⟨signed_prime hs (by simpa),signed_prime hs (by simpa)⟩

theorem both_added (hs : Admissible ps) (hp : p ∈ ps) :
    4 ≤ sAlg ps p ∧ 4 ≤ sAlg ps (-(p:ℤ)) := by
  rw [repeated hs (by simpa : (p:ℤ).natAbs ∈ ps),
    repeated hs (by simpa : (-(p:ℤ)).natAbs ∈ ps)]
  omega


open TwistCompatibility.Elliptic.Redei (realize qResidue signed symbol)

def support (ps : List ℕ) := (model.old ++ ps).toFinset

theorem support_good (hs : Admissible ps) (p : ℕ) (hp : p ∈ support ps) :
    p.Prime ∧ p ≠ 2 := by
  rcases List.mem_append.mp (List.mem_toFinset.mp hp) with h|h
  · exact ⟨Fresh.support.2.1.2.1 _ (List.mem_cons_of_mem _ h),
      fun e => (by decide : 2 ∉ model.old) (e ▸ h)⟩
  exact ⟨(hs.good _ h).1,(hs.good _ h).odd⟩

theorem symbols {q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p) :
    (CurveH.symbol p q).val = (symbol q p).val := by
  have hc := (Nat.coprime_primes hq hp).mpr hne
  have hg : Int.gcd (q:ℤ) p = 1 := by rw [Int.gcd_eq_natAbs]; exact hc
  rcases jacobiSym.eq_one_or_neg_one hg with h|h <;> simp [CurveH.symbol,symbol,h]
  rfl

theorem attain_arbitrarily (hs : Admissible ps) (N : ℕ) :
    ∃ q > N, q.Prime ∧ q ∉ 2 :: (extend ps).old ∧ sAlg ps q = 2 := by
  let z : ℕ → Bit := fun p => if p = 31 then 0 else 1
  obtain ⟨q,hq,hpr,ho,hn,hr,hz⟩ := realize _ (support_good hs) 2 z N
  change q % 8 = 5 at hr
  have h (p : ℕ) (hp : p ∈ support ps) : (CurveH.symbol p q).val = (z p).val := by
    rw [symbols (support_good hs p hp).1 hpr (fun e => hn (e ▸ hp))]
    exact congrArg ZMod.val (hz p hp)
  have he : q ∉ model.old ++ ps := fun hh => hn (List.mem_toFinset.mpr hh)
  have he' : q ∉ 2 :: model.old :=
    fun hh => (List.mem_cons.mp hh).elim ho (fun H => he (List.mem_append_left _ H))
  have ha : extra ps q = 0 := by
    apply all_zero
    intro p hp
    have h31 : p ≠ 31 := fun e => (hs.good _ hp).not_old (e ▸ (by decide : 31 ∈ places model.old))
    apply Fin.ext
    rw [h p (List.mem_toFinset.mpr (List.mem_append_right _ hp))]
    simp [z,h31]
    rfl
  have hk : index (newKey q) = 28 := by
    have hr' : (CurveH.twoIndex q).val = 2 := by
      change ((q:ℤ)%8).toNat / 2 = 2
      omega
    have ht (p : ℕ) (hp : p ∈ model.old) := h p (List.mem_toFinset.mpr (List.mem_append_left _ hp))
    change (CurveH.realIndex q).val + 2*(CurveH.twoIndex q).val + 8*(CurveH.symbol 3 q).val +
      16*(CurveH.symbol 7 q).val + 32*(CurveH.symbol 31 q).val = 28
    rw [hr',ht 3 (by decide),ht 7 (by decide),ht 31 (by decide)]
    rw [show (CurveH.realIndex q).val = 0 by simp [CurveH.realIndex,show ¬(q:ℤ) < 0 by omega]]
    rfl
  have hd : (q:ℤ).natAbs.Prime := hpr
  refine ⟨q,hq,hpr,fun hh => (List.mem_cons.mp hh).elim ho he,?_⟩
  rw [unshared hs hd (fun h => he (List.mem_append_right _ h)),ha,add_zero,
    new_prime_value hd he',hk,reduced_eq verified (by decide)]
  decide +kernel

theorem minimum (hs : Admissible ps) : IsLeast (SignedPrimes.attainedValues (sAlg ps)) 2 := by
  obtain ⟨q,_,hq,_,h⟩ := attain_arbitrarily hs 0
  exact ⟨⟨q,hq,h⟩,by rintro _ ⟨d,hp,rfl⟩;exact signed_prime hs hp⟩


theorem arbitrarily_many (n : ℕ) : ∃ ps, Admissible ps ∧ ps.length = n := by
  induction n with
  | zero => exact ⟨[],⟨by simp,by simp,by simp⟩,rfl⟩
  | succ n ih =>
    obtain ⟨ts,ht,hlen⟩ := ih
    obtain ⟨q,_,hq,ho,hn,hr,hz⟩ := realize _ (support_good ht) 0 (fun _ => 0) 0
    change q%8 = 1 at hr
    have h₄ : q%4 = 1 := by omega
    have odd := hq.odd_of_ne_two ho
    have h (p : ℕ) (hp : p ∈ support ts) : jacobiSym p q = 1 := by
      obtain ⟨hp',hp₂⟩ := support_good ht p hp
      let : Fact p.Prime := ⟨hp'⟩
      let : Fact q.Prime := ⟨hq⟩
      rw [← jacobiSym.legendreSym.to_jacobiSym,
        ← legendreSym.quadratic_reciprocity_one_mod_four h₄ hp₂,
        jacobiSym.legendreSym.to_jacobiSym]
      have he := (symbols hp' hq (fun e => hn (e ▸ hp))).trans
        (congrArg ZMod.val (show symbol q p = 0 from hz _ hp))
      unfold CurveH.symbol at he
      split at he
      · assumption
      · contradiction
    refine ⟨ts ++ [q],append_iff.mpr ⟨ht,⟨hq,hr,?_⟩,?_,?_⟩,by simp [hlen]⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · rw [jacobiSym.at_neg_one odd,ZMod.χ₄_nat_eq_if_mod_four]
        simp [h₄,Nat.odd_iff.mp odd]
      rcases List.mem_cons.mp ha with rfl|ha
      · rw [jacobiSym.at_two odd,ZMod.χ₈_nat_eq_if_mod_eight]
        simp [hr,Nat.odd_iff.mp odd]
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
      exact h p (List.mem_toFinset.mpr (List.mem_append_left _ hp))
    · exact fun hm => hn (List.mem_toFinset.mpr (List.mem_append_right _ hm))
    exact fun p hp => h p (List.mem_toFinset.mpr (List.mem_append_right _ hp))

theorem unbounded_full_blocks (n N : ℕ) :
    ∃ ps : List ℕ, Admissible ps ∧ ps.length = n ∧
      IsLeast (SignedPrimes.attainedValues (sAlg ps)) 2 ∧
      ∃ q > N, q.Prime ∧ q ∉ 2 :: (extend ps).old ∧ sAlg ps q = 2 := by
  obtain ⟨ts,ht,hn⟩ := arbitrarily_many n
  exact ⟨ts,ht,hn,minimum ht,attain_arbitrarily ht N⟩

end TwistCompatibility.Genus2.Curves.CurveF.Many

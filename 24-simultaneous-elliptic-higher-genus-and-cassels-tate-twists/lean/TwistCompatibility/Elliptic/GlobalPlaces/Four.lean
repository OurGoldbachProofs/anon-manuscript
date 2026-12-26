import TwistCompatibility.Elliptic.GlobalPlaces.OnePrime

noncomputable section
namespace TwistCompatibility.Elliptic.GlobalPlaces
open Descent

variable {p : ℕ} [Fact p.Prime] {c : Curve} {d : ℤ}

theorem unit_away {a : ℤ} (ha : a ≠ 0) (hp : p ∉ a.natAbs.primeFactors) :
    (a : ZMod p) ≠ 0 := by
  rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd]
  exact fun h => hp ((Fact.out : p.Prime).mem_primeFactors h (by omega))

theorem separated_away (s : Distinct c.H c.K) (he : c.ps.toFinset = badOdd c)
    (hp : p ≠ 2) (hn : p ∉ c.ps) : Separated p c.H c.K := by
  rw [← List.mem_toFinset,he,badOdd] at hn
  simp only [Finset.mem_erase,hp,ne_eq,not_false_eq_true,true_and,Finset.mem_union,not_or] at hn
  exact ⟨unit_away s.left hn.1.1,unit_away s.right hn.1.2,
    unit_away (sub_ne_zero.mpr s.apart) hn.2⟩

theorem source_unit (hc : ∀ q ∈ c.ps, q.Prime) (hp : p ≠ 2) (hn : p ∉ c.ps)
    {a : ℤ} (ha : a ∈ src c) : (a : ZMod p) ≠ 0 := by
  simp only [src,List.mem_cons,List.mem_map] at ha
  rcases ha with rfl|rfl|⟨q,hq,rfl⟩
  · simp
  · exact away_two hp
  let : Fact q.Prime := ⟨hc q hq⟩
  simpa using (ZMod.prime_ne_zero p q fun h => hn (h ▸ hq))

theorem input_units (hc : ∀ q ∈ c.ps, q.Prime) (hp : p ≠ 2) (hn : p ∉ c.ps)
    (v : Fin (dim c) → F) : Units p (input c v) := by
  have h (i : Fin (dim c)) : Units p (basis c i) := by
    have ha := source_unit hc hp hn (List.getElem_mem (basis_index c i))
    rw [basis,List.getElem?_eq_getElem (basis_index c i),Option.getD_some,column]
    split <;> simp [Units,ha]
  unfold Units input
  rw [Prod.fst_prod,Prod.snd_prod,Int.cast_prod,Int.cast_prod]
  constructor
  · apply Finset.prod_ne_zero_iff.mpr
    intro i _
    change ((↑((basis c i).1 ^ (v i).val)) : ZMod p) ≠ 0
    rw [Int.cast_pow]
    exact pow_ne_zero _ (h i).1
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  change ((↑((basis c i).2 ^ (v i).val)) : ZMod p) ≠ 0
  rw [Int.cast_pow]
  exact pow_ne_zero _ (h i).2

theorem new_odd (hd : unitInput c d) : d.natAbs ≠ 2 := by
  have := hd.1
  omega

theorem new_outside (hd : unitInput c d) (hq : d.natAbs.Prime) : d.natAbs ∉ c.ps := by
  intro h
  have hg := (hd.2 _ h).2.2
  rw [Int.gcd_eq_natAbs,Int.natAbs_natCast,Nat.gcd_self] at hg
  exact hq.ne_one hg

theorem unit_prime {q : ℕ} (hq : q.Prime) (he : d.natAbs = q) (hn : p ≠ q) :
    (d : ZMod p) ≠ 0 := by
  rwa [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd,he,
    Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hq]

theorem old_to_global (s : Distinct c.H c.K) (he : c.ps.toFinset = badOdd c)
    (hd : unitInput c d) (hq : d.natAbs.Prime) (v : Fin (dim c) → F)
    (hv : v ∈ oldConditions c d) (hr : Regular (input c v)) :
    Everywhere (d*c.H) (d*c.K) (input c v) ∧
      (let : Fact d.natAbs.Prime := ⟨hq⟩; localPair d.natAbs (input c v) = 0) := by
  let : Fact d.natAbs.Prime := ⟨hq⟩
  have hp := new_odd hd
  have hn := new_outside hd hq
  have hc : ∀ p ∈ c.ps, p.Prime := fun p h => (hd.2 p h).1
  have hu := unit_ne hd
  have hs : Distinct (d*c.H) (d*c.K) :=
    ⟨mul_ne_zero hu s.left,mul_ne_zero hu s.right,fun e => s.apart (mul_left_cancel₀ hu e)⟩
  apply restore hp (separated_away s he hp hn) hs rfl hr (input_units hc hp hn v)
    hv.1 (hv.2 2 List.mem_cons_self)
  intro p _ ho hne
  by_cases h : p ∈ c.ps
  · exact hv.2 _ (List.mem_cons_of_mem _ h)
  exact good_units ho (separated_twist (separated_away s he ho h) (unit_prime hq rfl hne))
    (input_units hc ho h v)

/-- The ambient parameters are exponent vectors on the old sources.
Only the defining tests use points at all places. -/
def simultaneousSet (c : Curve) (d : ℤ) : Set (Fin (dim c) → F) :=
  {v | Everywhere (d*c.H) (d*c.K) (input c v)}

theorem global_iff (hc : c ∈ examples) (hd : unitInput c d) (hq : d.natAbs.Prime)
    (v : Fin (dim c) → F) : v ∈ newKernel c d ↔ v ∈ simultaneousSet c d := by
  rw [kernel_iff hc hd]
  obtain ⟨hh,hk,hne⟩ := distinct_examples c hc
  exact ⟨fun hv => (old_to_global ⟨hh,hk,hne⟩ (exact_support _ hc).1 hd hq v hv
    (input_regular hc v)).1,fun hv => ⟨hv.1,fun p _ _ => hv.2 p⟩⟩

theorem cardinality (hc : c ∈ examples) (hd : unitInput c d) (hq : d.natAbs.Prime) :
    (simultaneousSet c d).ncard = 2 ^ Module.finrank F (newKernel c d) := by
  have he : simultaneousSet c d = (newKernel c d : Set (Fin (dim c) → F)) :=
    Set.ext fun v => (global_iff hc hd hq v).symm
  rw [he,← Nat.card_coe_set_eq]
  exact (Module.natCard_eq_pow_finrank (K := F) (V := ↥(newKernel c d))).trans
    (by rw [Nat.card_zmod])

theorem small_iff (hc : c ∈ examples) (hd : unitInput c d) (hq : d.natAbs.Prime) :
    (simultaneousSet c d).ncard ≤ 2 ↔ Module.finrank F (newKernel c d) ≤ 1 := by
  rw [cardinality hc hd hq]
  exact (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2) :
    2 ^ Module.finrank F (newKernel c d) ≤ 2^1 ↔ _)

/-- Each omitted curve gives a signed prime at which the other three have
at most two old source vectors satisfying every actual local point test. -/
theorem sharp_four_actual :
    (∀ i < 4, ∃ d : ℤ, d.natAbs.Prime ∧ (∀ c ∈ examples, unitInput c d) ∧
      ∀ c ∈ examples.eraseIdx i, (simultaneousSet c d).ncard ≤ 2) ∧
    ¬ (∃ d : ℤ, d.natAbs.Prime ∧ (∀ c ∈ examples, unitInput c d) ∧
      ∀ c ∈ examples, (simultaneousSet c d).ncard ≤ 2) := by
  obtain ⟨ht,hf⟩ := Boundary.EqNine.Sharp.prime_certificate
  constructor
  · intro i hi
    obtain ⟨d,hq,hd,h⟩ := ht i hi
    refine ⟨d,hq,hd,fun c hc => ?_⟩
    have he := List.mem_of_mem_eraseIdx hc
    exact (small_iff he (hd c he) hq).mpr (h _ hc)
  rintro ⟨d,hq,hd,h⟩
  exact hf ⟨d,hq,hd,fun c hc => (small_iff hc (hd c hc) hq).mp (h c hc)⟩

theorem trial_sizes {t : Trial} (ht : t ∈ trialsFour) :
    examples.map (fun c => (simultaneousSet c t.d).ncard) =
      t.values.map (fun n => 2^n) := by
  rw [← trial_exact ht,List.map_map]
  apply List.map_congr_left
  intro c hc
  exact cardinality hc ((trial_primes _ ht).2 _ hc) (trial_primes _ ht).1

end TwistCompatibility.Elliptic.GlobalPlaces

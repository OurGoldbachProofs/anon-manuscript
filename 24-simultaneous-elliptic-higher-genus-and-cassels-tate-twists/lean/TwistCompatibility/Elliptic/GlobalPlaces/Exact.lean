import TwistCompatibility.Elliptic.GlobalPlaces.SplitBoundary

noncomputable section
namespace TwistCompatibility.Elliptic.GlobalPlaces.Sources
open Descent
open Restoration (X)

variable (E : Normalized.Curve) {l : Label} {q p : ℕ}

theorem support (hp : p ≠ 2) (hn : p ∉ E.places) [Fact p.Prime] :
    Separated p E.H E.K := by
  simp only [Normalized.Curve.places,Finset.mem_erase,hp,ne_eq,not_false_eq_true,
    true_and,Finset.mem_union,not_or] at hn
  refine ⟨unit_away (Int.natCast_ne_zero.mpr E.Hpos) hn.1.1,
    unit_away (Int.natCast_ne_zero.mpr E.Kpos) hn.1.2,unit_away (sub_ne_zero.mpr ?_) hn.2⟩
  exact fun e => E.distinct (Int.ofNat_injective e)

theorem value_unit (hp : p ≠ 2) (hn : p ∉ E.places) [Fact p.Prime] (v : X E.places.card)
    (j : Fin 2) : ((value E v j) : ZMod p) ≠ 0 := by
  have hx (i : Fin E.places.card) : (E.p i : ZMod p) ≠ 0 := by
    let : Fact (E.p i).Prime := ⟨(E.prime_index i).1⟩
    exact ZMod.prime_ne_zero _ _ (fun e => hn (e.symm ▸ in_places E i))
  rw [value,Int.cast_mul,Int.cast_mul,Int.cast_prod,Int.cast_pow,Int.cast_pow]
  refine mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr ?_) (by simp))
    (pow_ne_zero _ (away_two hp))
  intro i _
  rw [Int.cast_pow,Int.cast_natCast]
  exact pow_ne_zero _ (hx i)

theorem vector_units (hp : p ≠ 2) (hn : p ∉ E.places) [Fact p.Prime] (v : X E.places.card) :
    Units p (vector E v) := ⟨value_unit E hp hn v 0,value_unit E hp hn v 1⟩

theorem twist_abs (l : Label) (q : ℕ) : (twist E (Redei.signed l q)).natAbs = q := by
  unfold twist
  split <;> simp [signed_abs]

theorem reconstruction (hq : q.Prime) (ho : q ≠ 2) (hn : q ∉ E.places)
    (hr : q % 8 = Redei.qResidue l) {v : X E.places.card} (hv : v ∈ equations E l q) :
    v ∈ candidates E l q ∧ (let : Fact q.Prime := ⟨hq⟩; localPair q (vector E v) = 0) := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨ht,hi⟩ := (boundary_iff E hq hr v).mp hv.2
  apply restore ho (support E ho hn) (twist_distinct E (signed_ne hq l)) (twist_abs E l q)
    (vector_regular E v) (vector_units E ho hn v) hi ht
  intro p _ hp he
  by_cases hm : p ∈ E.places
  · let i := E.places.equivFin ⟨p,hm⟩
    have h : E.p i = p := congrArg Subtype.val (E.places.equivFin.symm_apply_apply ⟨p,hm⟩)
    let : Fact (E.p i).Prime := ⟨(E.prime_index i).1⟩
    have loc := (indexed E (signed_ne hq l) (units E l hq hn) v).mp hv.1 i
    simpa only [h] using loc
  exact good_units hp (separated_twist (support E hp hm)
    (unit_prime hq (twist_abs E l q) he)) (vector_units E hp hm v)

/-- The old source equations are equivalent to the point conditions, including
the new ramified prime and every good prime. -/
theorem exact_set (hq : q.Prime) (ho : q ≠ 2) (hn : q ∉ E.places)
    (hr : q % 8 = Redei.qResidue l) :
    candidates E l q = (equations E l q : Set (X E.places.card)) :=
  Set.Subset.antisymm (containment E hq hn hr) fun _ hv =>
    (reconstruction E hq ho hn hr hv).1

theorem exact_size (hq : q.Prime) (ho : q ≠ 2) (hn : q ∉ E.places)
    (hr : q % 8 = Redei.qResidue l) :
    (candidates E l q).ncard = 2 ^ E.atPrime l q := by
  rw [exact_set E hq ho hn hr,size]

end TwistCompatibility.Elliptic.GlobalPlaces.Sources

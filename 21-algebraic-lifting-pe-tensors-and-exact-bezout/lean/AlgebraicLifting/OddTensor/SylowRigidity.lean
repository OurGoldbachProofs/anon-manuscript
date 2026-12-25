import AlgebraicLifting.OddTensor.SylowDimension
import AlgebraicLifting.OddTensor.CounterexampleOrbit
import AlgebraicLifting.OddTensor.CounterexampleIntransitive

/-!
The dimension test is at generic points. A parameter tuple is tested over every
extension it generates. Thus the test sees non-rational components, including
over a finite ground field.
-/
noncomputable section
namespace AlgebraicLifting.OddTensor

open MvPolynomial IntermediateField Finset MulAction
variable {d p r D : ℕ} {A K : Type} [Field K] {G : Subgroup (Equiv.Perm (Fin (d+1)))}

/-- A generic point of the coordinate plane, witnessed by independent indeterminates. -/
theorem generic_plane (K : Type) [Field K] (s : Finset A) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (t : A → E),
      (∀ i, i ∉ s → t i = 0) ∧ adjoin K (Set.range t) = ⊤ ∧ s.card ≤ Algebra.trdeg K E := by
  classical
  let R := MvPolynomial ↥s K
  let E := FractionRing R
  let u := IsScalarTower.toAlgHom K R E
  let t : A → E := fun i => if h : i ∈ s then u (X ⟨i, h⟩) else 0
  refine ⟨E, inferInstance, inferInstance, t, fun i hi => by simp [t, hi], ?_, ?_⟩
  · let L := adjoin K (Set.range t)
    have hmem (P : R) : u P ∈ L := by
      induction P using MvPolynomial.induction_on with
      | C c =>
        rw [show (C c : R) = algebraMap K R c from rfl, u.commutes]
        exact L.algebraMap_mem _
      | add P Q hP hQ =>
        rw [map_add]
        exact L.add_mem hP hQ
      | mul_X P i hP =>
        rw [map_mul]
        apply L.mul_mem hP
        apply subset_adjoin
        exact ⟨i.val, by simp [t, i.property]⟩
    apply top_unique
    intro z _
    obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective R z
    exact L.div_mem (hmem x) (hmem y)
  · have hi := (MvPolynomial.algebraicIndependent_X ↥s K).map' (f := u)
      (show Function.Injective u from IsFractionRing.injective R E)
    simpa only [Cardinal.mk_fintype, Fintype.card_coe] using hi.cardinalMk_le_trdeg

variable [Fintype A]

/-- Rank rigidity of all polynomial families of a specified degree bound. -/
def UniversalRankRigidity (G : Subgroup (Equiv.Perm (Fin (d+1)))) (K A : Type)
    [Field K] [Fintype A] (D r : ℕ) : Prop :=
  ∀ T : (Fin (d+1) → A) → MvPolynomial A K, (∀ a, (T a).totalDegree ≤ D) →
    PositionInvariant G T → (∀ i, T (fun _ => i) = X i) →
    ∀ (E : Type) [Field E] [Algebra K E] (t : A → E),
      adjoin K (Set.range t) = ⊤ → (flat (aeval t ∘ T)).rank ≤ r → Algebra.trdeg K E ≤ r

theorem failure_of_coordinate_plane (hD : 1 ≤ D)
    (s : Finset A) (hs : r < s.card)
    (T : (Fin (d+1) → A) → MvPolynomial A K) (hT : ∀ a, (T a).IsHomogeneous 1)
    (hi : PositionInvariant G T) (hd : ∀ i, T (fun _ => i) = X i)
    (hr : ∀ (E : Type) [Field E] [Algebra K E] (t : A → E),
      (∀ i, i ∉ s → t i = 0) → (flat (aeval t ∘ T)).rank ≤ r) :
    ¬ UniversalRankRigidity G K A D r := by
  intro h
  obtain ⟨E, hE, hKE, t, ht, ha, he⟩ := generic_plane K s
  have hle := h T (fun a => (hT a).totalDegree_le.trans hD) hi hd E t ha (hr E t ht)
  exact (not_le.mpr (show (r : Cardinal) < s.card by exact_mod_cast hs)) (he.trans hle)

theorem rank_one_failure [Nontrivial A] (hD : 1 ≤ D)
    (h : ¬ IsPretransitive G (Fin (d+1))) :
    ¬ UniversalRankRigidity G K A D 1 := by
  classical
  obtain ⟨T, hT, hi, hd, hr⟩ := exists_intransitive_pencil (A := A) (K := K) h
  exact failure_of_coordinate_plane hD univ (by simpa using Fintype.one_lt_card (α := A))
    T hT hi hd (fun E _ _ t _ => hr E t)

variable [CharP K p]

theorem rank_one_rigidity (hm : p ∣ d+1) (hG : IsPretransitive G (Fin (d+1))) :
    UniversalRankRigidity G K A D 1 := by
  intro T _ hi hd E _ _ t ht hr
  have := charP_of_injective_algebraMap (algebraMap K E).injective p
  simpa only [Nat.cast_one] using trdeg_rank_one hm hG T hi hd t ht hr

theorem rank_one_iff_transitive [Nontrivial A] (hm : p ∣ d+1) (hD : 1 ≤ D) :
    UniversalRankRigidity G K A D 1 ↔ IsPretransitive G (Fin (d+1)) :=
  ⟨fun h => by_contra fun hn => rank_one_failure hD hn h, rank_one_rigidity hm⟩

/-- Any exceptional orbit gives an `r+1` dimensional coordinate plane of rank
at most `r`. In particular one pencil suffices over every extension field. -/
theorem bad_orbit_plane (A K : Type) [Field K] [CharP K p] [Fintype A]
    (hr : 2 ≤ r) (hn : r < Fintype.card A) {b : Fin (d+1) → Bool}
    (hb : ¬ Pure b) (hbad : ¬p ∣ (wordOrbit G b).ncard) :
    ∃ (s : Finset A) (T : (Fin (d+1) → A) → MvPolynomial A K),
      s.card = r + 1 ∧ (∀ a, (T a).IsHomogeneous 1) ∧ PositionInvariant G T ∧
      (∀ i, T (fun _ => i) = X i) ∧
      ∀ (E : Type) [Field E] [Algebra K E] (t : A → E),
        (∀ i, i ∉ s → t i = 0) → (flat (aeval t ∘ T)).rank ≤ r := by
  classical
  obtain ⟨s, -, hs⟩ := exists_subset_card_eq (s := (univ : Finset A))
    (show r ≤ #univ by simpa using hn.le)
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (show 1 < #s by omega)
  obtain ⟨z, -, hz⟩ := exists_mem_notMem_of_card_lt_card
    (show #s < #(univ : Finset A) by simpa [hs])
  have huz : u ≠ z := fun h => hz (h ▸ hu)
  have hvz : v ≠ z := fun h => hz (h ▸ hv)
  refine ⟨insert z s, orbitPencil G u v z b, by rw [card_insert_of_notMem hz, hs],
    orbitPencil_linear _ _ _ _, orbitPencil_invariant _ _ _ _,
    orbitPencil_diagonal huv huz hvz hb hbad, ?_⟩
  intro E _ _ t ht
  exact (orbitPencil_rank huv huz hvz b s hu hv t
    (fun i hi h => ht i (by simp [h, hi]))).trans hs.le

theorem rigidity_of_mixed (hm : p ∣ d+1) (hG : MixedDivisible p G A) :
    UniversalRankRigidity G K A D r := by
  intro T _ hi hd E _ _ t ht hr
  have := charP_of_injective_algebraMap (algebraMap K E).injective p
  exact (trdeg_of_mixed hm hG T hi hd t ht).trans (Nat.cast_le.mpr hr)

variable [Fact p.Prime]

theorem rank_rigidity_iff_mixed (hD : 1 ≤ D) (hr : 2 ≤ r) (hn : r < Fintype.card A)
    (hd : 2 ≤ d+1) :
    UniversalRankRigidity G K A D r ↔ MixedDivisible p G Bool := by
  classical
  constructor
  · intro h b hb
    by_contra hn'
    obtain ⟨s, T, hs, hT, hi, he, hR⟩ := bad_orbit_plane A K hr hn hb hn'
    exact failure_of_coordinate_plane hD s (by omega) T hT hi he hR h
  · intro h
    obtain ⟨-, e, he, hdeg⟩ := (mixed_iff_power hd).mp h
    have hm : p ∣ d+1 := hdeg.symm ▸ dvd_pow_self p (by omega : e ≠ 0)
    exact rigidity_of_mixed hm ((mixed_iff_all_alphabets.mp h) A)

theorem rank_rigidity_iff_sylow (hD : 1 ≤ D) (hr : 2 ≤ r) (hn : r < Fintype.card A)
    (hd : 2 ≤ d+1) :
    UniversalRankRigidity G K A D r ↔ ∀ P : Sylow p G, IsPretransitive P (Fin (d+1)) :=
  (rank_rigidity_iff_mixed hD hr hn hd).trans mixed_iff_sylow

theorem all_ranks_iff_power (hD : 1 ≤ D) (hn : 3 ≤ Fintype.card A) (hd : 2 ≤ d+1) :
    (∀ r, UniversalRankRigidity G K A D r) ↔
      IsPretransitive G (Fin (d+1)) ∧ ∃ e ≥ 1, d+1 = p ^ e := by
  rw [← mixed_iff_power (A := Bool) hd]
  constructor
  · exact fun h => (rank_rigidity_iff_mixed hD le_rfl hn hd).mp (h 2)
  · intro h r
    obtain ⟨-, e, he, hdeg⟩ := (mixed_iff_power hd).mp h
    have hm : p ∣ d+1 := hdeg.symm ▸ dvd_pow_self p (by omega : e ≠ 0)
    exact rigidity_of_mixed hm ((mixed_iff_all_alphabets.mp h) A)

include p in
/-- For each nontrivial intermediate rank the geometric and formal criteria coincide. -/
theorem rank_rigidity_iff_cancellation (hD : 1 ≤ D) (hr : 2 ≤ r) (hn : r < Fintype.card A)
    (hd : 2 ≤ d+1) :
    UniversalRankRigidity G K A D r ↔ UniversalCancellation G K A D := by
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [rank_rigidity_iff_mixed (p := p) hD hr hn hd, cancellation_iff_mixed (p := p) hD,
    mixed_iff_power hd, mixed_iff_power hd]

end AlgebraicLifting.OddTensor

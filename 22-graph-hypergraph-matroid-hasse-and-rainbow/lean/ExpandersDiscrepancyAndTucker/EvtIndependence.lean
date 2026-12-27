module
public import ExpandersDiscrepancyAndTucker.EvtSharp

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
open Finset
namespace ExpandersDiscrepancyAndTucker.Events

variable {V : Type*} [DecidableEq V]

variable {Ω : Type*} (G : Net V) (L : Law V Ω)

/-- Equality on the joint absence events determines every atom of the Boolean algebra. -/
theorem cylinder_zero (w : Ω → ℝ) (S : Finset V)
    (h : ∀ T ⊆ S, (∑ x ∈ L.space, if Disjoint (L.occ x) T then w x else 0) = 0)
    (U : Finset V) :
    (∑ x ∈ L.space, if L.occ x ∩ S = U then w x else 0) = 0 := by
  have cell (A B : Finset V) (ha : A ⊆ S) (hb : B ⊆ S) :
      (∑ x ∈ L.space, if A ⊆ L.occ x ∧ Disjoint (L.occ x) B then w x else 0) = 0 := by
    induction A using Finset.induction_on generalizing B with
    | empty => simpa using h B hb
    | @insert i A hi ih =>
      obtain ⟨his,has⟩ := insert_subset_iff.1 ha
      have h' := congrArg₂ (fun x y : ℝ => x-y) (ih B has hb)
        (ih (insert i B) has (insert_subset his hb))
      simp only [sub_zero, ← sum_sub_distrib] at h'
      refine Eq.trans (sum_congr rfl fun x _ => ?_) h'
      simp only [insert_subset_iff,disjoint_insert_right]
      split_ifs <;> grind
  by_cases hu : U ⊆ S
  · refine Eq.trans (sum_congr rfl fun x _ => ?_) (cell U (S \ U) hu sdiff_subset)
    have he : L.occ x ∩ S = U ↔ U ⊆ L.occ x ∧ Disjoint (L.occ x) (S \ U) := by
      simp only [Finset.ext_iff,mem_inter,subset_iff,disjoint_left,mem_sdiff]
      rw [subset_iff] at hu
      grind
    simp [he]
  · refine sum_eq_zero fun x _ => ?_
    rw [ite_eq_right (show ¬ L.occ x ∩ S = U from fun he => hu (he ▸ inter_subset_right))]

/-- Independence of each event from every Boolean combination on nonneighbors. -/
def independentOn : Prop :=
  ∀ i S, i ∉ S → Disjoint S (G.adj i) → ∀ B : Finset (Finset V),
    (∑ x ∈ L.space, if i ∈ L.occ x ∧ L.occ x ∩ S ∈ B then L.wt x else 0) =
      hit L i * ∑ x ∈ L.space, if L.occ x ∩ S ∈ B then L.wt x else 0

theorem hit_sum (i : V) :
    hit L i = ∑ x ∈ L.space, if i ∈ L.occ x then L.wt x else 0 := by
  rw [hit, ← L.unit, clearMass, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : i ∈ L.occ x <;> simp [h]

theorem split_hit (i : V) (S : Finset V) :
    (∑ x ∈ L.space, if i ∈ L.occ x ∧ Disjoint (L.occ x) S then L.wt x else 0) =
      clearMass L S - clearMass L (insert i S) := by
  simp only [clearMass, ← sum_sub_distrib, disjoint_insert_right]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> grind

theorem dependency_iff : dependency G L ↔ independentOn G L := by
  constructor
  · intro dep i S hi hd B
    let w := fun x => (if i ∈ L.occ x then L.wt x else 0) - hit L i * L.wt x
    have h (T : Finset V) (ht : T ⊆ S) :
        (∑ x ∈ L.space, if Disjoint (L.occ x) T then w x else 0) = 0 := by
      have h' : clearMass L T - clearMass L (insert i T) - hit L i * clearMass L T = 0 := by
        rw [dep i T (fun e => hi (ht e)) (hd.mono_left ht)]
        ring
      rw [← split_hit,clearMass,mul_sum,← sum_sub_distrib] at h'
      refine Eq.trans (sum_congr rfl fun x _ => ?_) h'
      unfold w
      split_ifs <;> grind
    have hz : (∑ x ∈ L.space, if L.occ x ∩ S ∈ B then w x else 0) = 0 := by
      have hh := sum_eq_zero (s := B) (fun U _ => cylinder_zero L w S h U)
      rw [sum_comm] at hh
      simpa using hh
    rw [← sub_eq_zero, mul_sum, ← sum_sub_distrib]
    refine Eq.trans (sum_congr rfl fun x _ => ?_) hz
    unfold w
    split_ifs <;> grind
  intro dep i S hi hd
  have h := dep i S hi hd {∅}
  simp only [mem_singleton, ← disjoint_iff_inter_eq_empty, split_hit] at h
  change clearMass L S - clearMass L (insert i S) = hit L i * clearMass L S at h
  linarith

universe u
theorem exactCriterion {J : Type u} [DecidableEq J] [Fintype J] (H : Net J) (p : J → ℝ)
    (hp : ∀ i, 0 ≤ p i) :
    (∀ S, 0 < poly H p S) ↔
      ∀ (Ω : Type u) (P : Law J Ω), independentOn H P → (∀ i, hit P i ≤ p i) →
        0 < clearMass P univ ∧ poly H p univ ≤ clearMass P univ := by
  constructor
  · intro pos Ω P dep hu
    have lower := shearerLower H p P hp ((dependency_iff H P).2 dep) hu pos univ
    exact ⟨(pos _).trans_le lower,lower⟩
  · intro h
    exact (shearerIff H p hp).2 fun P dep hu => (h _ P ((dependency_iff H P).1 dep) hu).1

open Classical in
omit [DecidableEq V] in
theorem uniformPolynomial (c : ℝ) (S : Finset V) :
    poly G (fun _ => c) S =
      ∑ T ∈ S.powerset.filter (free G), (-c) ^ T.card := by
  rw [sum_filter]
  simp [poly,mon]

/-- The universal avoidance property at a given degree cap. -/
def universal (D : ℕ) (c : ℝ) : Prop :=
  ∀ (J : Type) [DecidableEq J] [Fintype J] (H : Net J) (Ω : Type) (P : Law J Ω),
    (∀ i, #(H.adj i) ≤ D) → independentOn H P → (∀ i, hit P i ≤ c) → 0 < clearMass P univ

attribute [local instance] Tree.fin Tree.deq

theorem uniformCriterion (D : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    universal D c ↔
      if D = 0 then c < 1 else if D = 1 then c < 1 / 2 else c ≤ critical D := by
  constructor
  · intro h
    split
    · rename_i he
      subst D
      by_contra! hbad
      obtain ⟨_,P,hd,hp,hz⟩ := loneBoundary
      have h' := h _ (cliqueNet 1) _ P (by intro; simp [cliqueDegree])
        ((dependency_iff _ _).1 hd) (fun i => (hp i).trans_le hbad)
      exact h'.ne hz.symm
    · split
      · rename_i he
        subst D
        by_contra! hbad
        obtain ⟨_,P,hd,hp,hz⟩ := pairBoundary
        have h' := h _ (cliqueNet 2) _ P (by intro; simp [cliqueDegree])
          ((dependency_iff _ _).1 hd) (fun i => (hp i).trans_le hbad)
        exact h'.ne hz.symm
      · by_contra! hbad
        obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show D ≠ 0 by omega)
        obtain ⟨n,P,hdeg,hd,hp,hz⟩ := treeObstruction (d := d) (by omega) hbad
        have h' := h _ (regular d n).graph _ P hdeg ((dependency_iff _ _).1 hd) hp
        exact h'.ne hz.symm
  intro h J _ _ H Ω P hd hp hu
  have pos : ∀ S, 0 < poly H (fun _ => c) S := by
    split at h
    · subst D
      exact degreeZero _ _ (fun i => Nat.eq_zero_of_le_zero (hd i)) (fun _ => h)
    · split at h
      · subst D
        exact degreeOne _ _ hd (fun _ => h)
      · exact degreeThreshold _ _ (D := D) (by omega) hd (fun _ => h)
  exact (pos _).trans_le (shearerLower _ _ _ (fun _ => hc)
    ((dependency_iff _ _).2 hp) hu pos univ)

end ExpandersDiscrepancyAndTucker.Events

import AlgebraicLifting.OddTensor.Orbit

/-!
The precomposition action on words is kept local. In particular the alphabet
may itself be a permutation representation, with no ambiguity about the action.
-/
noncomputable section
namespace AlgebraicLifting.OddTensor

open MulAction
variable {d p : ℕ} {A : Type} {G : Subgroup (Equiv.Perm (Fin d))}

@[instance_reducible] def wordAction (G : Subgroup (Equiv.Perm (Fin d))) (A : Type) :
    MulAction G (Fin d → A) where
  smul g a := a ∘ g.val.symm
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

def wordOrbit (G : Subgroup (Equiv.Perm (Fin d))) (a : Fin d → A) : Set (Fin d → A) :=
  let := wordAction G A
  orbit G a

theorem mem_wordOrbit {a b : Fin d → A} :
    b ∈ wordOrbit G a ↔ ∃ g : G, a ∘ g.val = b := by
  let := wordAction G A
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g⁻¹, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g⁻¹, rfl⟩

theorem wordOrbit_eq_iff {a b : Fin d → A} :
    wordOrbit G b = wordOrbit G a ↔ b ∈ wordOrbit G a := by
  let := wordAction G A
  exact orbit_eq_iff

theorem pure_of_mem_wordOrbit {a b : Fin d → A} (h : b ∈ wordOrbit G a)
    (hb : Pure b) : Pure a := by
  obtain ⟨g, rfl⟩ := mem_wordOrbit.mp h
  obtain ⟨i, hi⟩ := hb
  exact ⟨i, funext fun j => by simpa using congrFun hi (g.val.symm j)⟩

/-- The divisibility condition is imposed separately on each orbit. -/
def MixedDivisible (p : ℕ) (G : Subgroup (Equiv.Perm (Fin d))) (A : Type) : Prop :=
  ∀ a : Fin d → A, ¬ Pure a → p ∣ (wordOrbit G a).ncard

variable [hp : Fact p.Prime]

theorem sylow_transitive_iff_power (hd : 2 ≤ d) (P : Sylow p G) :
    IsPretransitive P (Fin d) ↔
      IsPretransitive G (Fin d) ∧ ∃ e ≥ 1, d = p ^ e := by
  let i : Fin d := ⟨0, by omega⟩
  constructor
  · intro h
    obtain ⟨e, he⟩ := P.isPGroup.card_orbit i
    rw [orbit_eq_univ, Nat.card_univ, Nat.card_fin] at he
    refine ⟨⟨fun x y => ?_⟩, e, ?_, he⟩
    · obtain ⟨g, hg⟩ := exists_smul_eq P x y
      exact ⟨g.val, hg⟩
    · by_contra! hl
      rw [show e = 0 by omega, pow_zero] at he
      omega
  · rintro ⟨h, e, -, he⟩
    let H := stabilizer G i
    have hdv : H.index ∣ H.relIndex P * P.index := by
      rw [← Subgroup.inf_relIndex_right, Subgroup.relIndex_mul_index inf_le_right]
      exact Subgroup.index_dvd_of_le inf_le_left
    rw [show H.index = p ^ e by
      rw [show H = stabilizer G i from rfl, index_stabilizer_of_transitive, Nat.card_fin, he]] at hdv
    have hdv' := (hp.out.coprime_pow_of_not_dvd P.not_dvd_index).symm.dvd_of_dvd_mul_right hdv
    rw [Subgroup.relIndex, stabilizer_subgroupOf, index_stabilizer] at hdv'
    rw [isPretransitive_iff_orbit_eq_univ i]
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    rw [Set.ncard_univ, Nat.card_fin]
    refine he.le.trans ?_
    exact Nat.le_of_dvd ((Set.ncard_pos (Set.toFinite _)).mpr ⟨i, mem_orbit_self i⟩) hdv'

theorem mixed_of_sylow [NeZero d] (P : Sylow p G) (h : IsPretransitive P (Fin d)) :
    MixedDivisible p G A := by
  let := wordAction G A
  intro a ha
  by_contra hbad
  obtain ⟨b, hb⟩ := P.isPGroup.nonempty_fixed_point_of_prime_not_dvd_card
    (orbit G a) (by simpa [wordOrbit] using hbad)
  apply ha
  refine pure_of_mem_wordOrbit (G := G) b.property ⟨b.val 0, funext fun j => ?_⟩
  obtain ⟨g, hg⟩ := exists_smul_eq P j (0 : Fin d)
  have he : b.val ∘ g.val.val.symm = b.val := congrArg Subtype.val (hb g)
  have hg' : g.val.val j = 0 := hg
  simpa [g.val.val.symm_apply_eq.mpr hg'.symm] using congrFun he 0

/-- An intransitive Sylow subgroup fixes the coloring of one of its orbits. -/
theorem sylow_of_mixed (P : Sylow p G) [Nontrivial A] (hm : MixedDivisible p G A) :
    IsPretransitive P (Fin d) := by
  classical
  let := wordAction G A
  obtain ⟨u, v, huv⟩ := exists_pair_ne A
  refine ⟨fun x y => ?_⟩
  let a := fun j : Fin d => if j ∈ orbit P x then u else v
  have hs : P.toSubgroup ≤ stabilizer G a := by
    intro g hg
    change a ∘ g.val.symm = a
    funext j
    have hmem : g.val.symm j ∈ orbit P x ↔ j ∈ orbit P x := by
      have h : orbit P (g.val.symm j) = orbit P j :=
        orbit_eq_iff.mpr ⟨(⟨g, hg⟩ : P)⁻¹, rfl⟩
      rw [← orbit_eq_iff, h, orbit_eq_iff]
    simp [a, hmem]
  have ha : Pure a := by
    by_contra h
    apply P.not_dvd_index
    apply dvd_trans _ (Subgroup.index_dvd_of_le hs)
    rw [index_stabilizer]
    exact hm a h
  obtain ⟨z, hz⟩ := ha
  by_contra hy
  have h : a x = a y := by rw [hz]
  exact huv (by simpa [a, mem_orbit_self, show y ∉ orbit P x from hy] using h)


theorem mixed_iff_sylow [NeZero d] [Nontrivial A] :
    MixedDivisible p G A ↔ ∀ P : Sylow p G, IsPretransitive P (Fin d) :=
  ⟨fun hm P => sylow_of_mixed P hm, fun h =>
    let P : Sylow p G := Classical.arbitrary _
    mixed_of_sylow P (h P)⟩

theorem mixed_iff_some_sylow [NeZero d] [Nontrivial A] :
    MixedDivisible p G A ↔ ∃ P : Sylow p G, IsPretransitive P (Fin d) :=
  ⟨fun hm => ⟨Classical.arbitrary _, sylow_of_mixed _ hm⟩,
    fun ⟨P, h⟩ => mixed_of_sylow P h⟩

theorem mixed_iff_power [Nontrivial A] (hd : 2 ≤ d) :
    MixedDivisible p G A ↔
      IsPretransitive G (Fin d) ∧ ∃ e ≥ 1, d = p ^ e := by
  let : NeZero d := ⟨by omega⟩
  rw [mixed_iff_some_sylow]
  exact ⟨fun ⟨P, h⟩ => (sylow_transitive_iff_power hd P).mp h,
    fun h => ⟨Classical.arbitrary _, (sylow_transitive_iff_power hd _).mpr h⟩⟩

theorem mixed_iff_all_alphabets [NeZero d] [Nontrivial A] :
    MixedDivisible p G A ↔ ∀ B : Type, MixedDivisible p G B := by
  constructor
  · intro h B
    obtain ⟨P, hP⟩ := mixed_iff_some_sylow.mp h
    exact mixed_of_sylow P hP
  · exact fun h => h A

end AlgebraicLifting.OddTensor

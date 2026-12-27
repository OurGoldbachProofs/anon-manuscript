import Mathlib
import OddCoveringSystemsDistortion.CoverDefs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddCoveringSystemsDistortion

/-- Checking one period is sufficient, including when residues are unreduced. -/
def coversBlock (L : List Class) (Q : ℕ) : Bool :=
  (List.range Q).all (fun n => L.any (fun c => n % c.2 == c.1 % c.2))

theorem coversBlock_iff {L : List Class} {Q : ℕ} (hQ : 0 < Q)
    (hd : ∀ c ∈ L, c.2 ∣ Q) : coversBlock L Q = true ↔ Covers L := by
  simp only [coversBlock, List.all_eq_true, List.mem_range, List.any_eq_true, beq_iff_eq]
  constructor
  · intro h n
    obtain ⟨c, hc, hx⟩ := h (n % Q) (Nat.mod_lt _ hQ)
    exact ⟨c, hc, (Nat.mod_mod_of_dvd _ (hd c hc)).symm.trans hx⟩
  · exact fun h n _ => h n

/-- No residue class can be removed without losing coverage. -/
def EssentialClasses (L : List Class) : Prop :=
  ∀ c ∈ L, ¬Covers (L.erase c)

def checkWitnesses (L : List Class) (xs : List ℕ) : Bool :=
  L.all (fun c => xs.any (fun n => !(L.erase c).any (fun d => n % d.2 == d.1 % d.2)))

theorem essential_of_witnesses {L : List Class} {xs : List ℕ}
    (h : checkWitnesses L xs = true) : EssentialClasses L := by
  intro c hc ha
  obtain ⟨n, _, hn⟩ := List.any_eq_true.mp (List.all_eq_true.mp h c hc)
  obtain ⟨d, hd, he⟩ := ha n
  have hy : (L.erase c).any (fun e => n % e.2 == e.1 % e.2) = true :=
    List.any_eq_true.mpr ⟨d, hd, beq_iff_eq.mpr he⟩
  simp [hy] at hn

def CertifiedCover (L : List Class) (m Q : ℕ) : Prop :=
  Proper L ∧ Distinct L ∧ (L.map Prod.snd).min? = some m ∧ period L = Q ∧
  Covers L ∧ CoversInt L ∧ EssentialClasses L

theorem certify_classes {L : List Class} {m Q : ℕ} (xs : List ℕ)
    (hp : L.all (fun c => 2 ≤ c.2) = true)
    (hd : (L.map Prod.snd).Nodup) (hm : (L.map Prod.snd).min? = some m)
    (hq : period L = Q) (hb : coversBlock L Q = true)
    (hw : checkWitnesses L xs = true) : CertifiedCover L m Q := by
  have hp' : Proper L := fun c h => of_decide_eq_true (List.all_eq_true.mp hp c h)
  have hQ : 0 < Q := hq ▸ period_pos hp'
  have hc : Covers L := (coversBlock_iff hQ (fun _ h => hq ▸ modulus_dvd_period h)).mp hb
  exact ⟨hp', hd, hm, hq, hc, (covers_iff_int hp').mp hc, essential_of_witnesses hw⟩

/-- Equality in the reciprocal budget alone does not enforce a partition. -/
theorem reciprocal_budget_counterexample :
    ∃ L : List Class, Proper L ∧ Distinct L ∧ reciprocalSum L = 1 ∧ ¬Covers L ∧
      ¬DisjointClasses L := by
  refine ⟨[(0,2), (0,3), (0,6)], ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Proper]
  · simp [Distinct]
  · norm_num [reciprocalSum]
  · intro h
    have h' := (covers_iff_count _).mp h 1
    exact (by decide : ¬1 ≤ classCount [(0,2), (0,3), (0,6)] 1) h'
  · intro h
    exact (by decide : ¬classCount [(0,2), (0,3), (0,6)] 0 ≤ 1) (h 0)

/-- Odd moduli can partition the integers if repetitions are permitted. -/
theorem repeated_odd_counterexample :
    ∃ L : List Class, Proper L ∧ ¬Distinct L ∧ (∀ c ∈ L, Odd c.2) ∧ ExactCover L := by
  refine ⟨[(0,3), (1,3), (2,3)], ?_, ?_, ?_, ?_⟩
  · norm_num [Proper]
  · simp [Distinct]
  · simp [show Odd 3 by decide]
  · intro n
    have hlt := Nat.mod_lt n (by decide : 0 < 3)
    rw [←classCount_mod (Q := 3) (by simp)]
    interval_cases n % 3 <;> decide

/-- Erdős's five classes. -/
def erdosClasses : List Class :=
  [(0,2), (0,3), (1,4), (5,6), (7,12)]

/-- Dalton and Trifonov, Extreme Covering Systems, Section 4, p. 17. -/
def classesMinimumThree : List Class :=
  [(2,3), (3,4), (4,5), (4,6), (5,8), (8,10), (9,12), (12,15), (10,20),
   (1,24), (6,30), (0,60)]

/-- Dalton and Trifonov, Extreme Covering Systems, Section 4, p. 18. -/
def classesMinimumFour : List Class :=
  [(3,4), (4,5), (2,6), (5,8), (6,9), (8,10), (10,12), (10,15), (12,18), (12,20),
   (17,24), (16,30), (9,36), (33,40), (0,45), (1,60), (57,72), (36,90), (97,120), (162,180)]

theorem erdos_certified : CertifiedCover erdosClasses 2 12 := by
  apply certify_classes [2,3,1,11,7] <;> decide +kernel

theorem minimum_three_certified : CertifiedCover classesMinimumThree 3 120 := by
  apply certify_classes [2,3,24,16,13,18,33,12,30,1,6,0] <;> decide +kernel

theorem minimum_four_certified : CertifiedCover classesMinimumFour 4 360 := by
  apply certify_classes [3,4,2,5,6,18,22,25,30,52,17,16,81,73,0,1,57,36,97,162] <;> decide +kernel

end OddCoveringSystemsDistortion

#print axioms OddCoveringSystemsDistortion.coversBlock_iff
#print axioms OddCoveringSystemsDistortion.essential_of_witnesses
#print axioms OddCoveringSystemsDistortion.certify_classes
#print axioms OddCoveringSystemsDistortion.reciprocal_budget_counterexample
#print axioms OddCoveringSystemsDistortion.repeated_odd_counterexample
#print axioms OddCoveringSystemsDistortion.erdos_certified
#print axioms OddCoveringSystemsDistortion.minimum_three_certified
#print axioms OddCoveringSystemsDistortion.minimum_four_certified

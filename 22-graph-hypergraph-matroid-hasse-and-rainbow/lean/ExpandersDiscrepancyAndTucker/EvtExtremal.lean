module
public import ExpandersDiscrepancyAndTucker.EvtMass

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
open Finset
namespace ExpandersDiscrepancyAndTucker.Events

variable {V : Type*} [DecidableEq V]

variable (G : Net V) (p : V → ℝ)

/-- Mass of outcomes containing every event in T and avoiding every event in B. -/
def cyl (T B : Finset V) : ℝ :=
  mon G p T * poly G p (B \ T.biUnion G.adj)

theorem cyl_split {T B : Finset V} {i : V} (ht : i ∉ T) (hb : i ∉ B) :
    cyl G p T B = cyl G p T (insert i B) + cyl G p (insert i T) B := by
  unfold cyl
  rw [mon_insert G p ht, biUnion_insert]
  by_cases hd : Disjoint T (G.adj i)
  · have hi : i ∉ T.biUnion G.adj := by
      intro h
      obtain ⟨j,hj,hij⟩ := mem_biUnion.1 h
      exact disjoint_left.1 hd hj (G.symm hij)
    rw [ite_eq_left hd, show insert i B \ T.biUnion G.adj = insert i (B \ T.biUnion G.adj)
          by ext; simp; grind,
        poly_insert G p (show i ∉ B \ T.biUnion G.adj from fun h => hb (mem_sdiff.1 h).1),
        show B \ (G.adj i ∪ T.biUnion G.adj) = (B \ T.biUnion G.adj) \ G.adj i
          by ext; simp; grind]
    ring
  · obtain ⟨j,hj,hji⟩ := not_disjoint_iff.1 hd
    have hi : i ∈ T.biUnion G.adj := mem_biUnion.2 ⟨j,hj,G.symm hji⟩
    rw [ite_eq_right hd, show insert i B \ T.biUnion G.adj = B \ T.biUnion G.adj
          by ext; simp; grind, zero_mul, add_zero]

theorem sum_cyl (R : Finset V) (T B : Finset V) (ht : Disjoint R T) (hb : Disjoint R B) :
    (∑ U ∈ R.powerset, cyl G p (U ∪ T) ((R \ U) ∪ B)) = cyl G p T B := by
  induction R using Finset.induction_on generalizing T B with
  | empty => simp
  | @insert i R hi ih =>
    obtain ⟨hit,ht⟩ := disjoint_insert_left.1 ht
    obtain ⟨hib,hb⟩ := disjoint_insert_left.1 hb
    rw [sum_powerset_insert hi, cyl_split G p hit hib,
      ← ih T (insert i B) ht (disjoint_insert_right.2 ⟨hi,hb⟩),
      ← ih (insert i T) B (disjoint_insert_right.2 ⟨hi,ht⟩) hb]
    congr 1
    · refine sum_congr rfl fun U hu => ?_
      have hn : i ∉ U := fun h => hi (mem_powerset.1 hu h)
      congr 1
      ext; simp; grind
    · refine sum_congr rfl fun U hu => ?_
      congr 1 <;> ext <;> simp
      grind

def atom (S T : Finset V) := cyl G p T (S \ T)

theorem atom_avoid (S B : Finset V) :
    (∑ T ∈ S.powerset, if Disjoint T B then atom G p S T else 0) = poly G p (S ∩ B) := by
  have h : S.powerset.filter (fun T => Disjoint T B) = (S \ B).powerset := by
    ext T
    simp only [mem_filter, mem_powerset, subset_iff, mem_sdiff, disjoint_left]
    grind
  rw [← sum_filter, h]
  have d : Disjoint (S \ B) (S ∩ B) := by simp [disjoint_left]; grind
  have k := sum_cyl G p (S \ B) ∅ (S ∩ B) (by simp) d
  simp only [union_empty, show cyl G p ∅ (S ∩ B) = poly G p (S ∩ B) by simp [cyl]] at k
  rw [← k]
  refine sum_congr rfl fun T hT => ?_
  have hd : ∀ j ∈ T, j ∉ B := fun j hj => (mem_sdiff.1 (mem_powerset.1 hT hj)).2
  unfold atom
  congr 1
  ext; simp; grind

def extreme (S : Finset V) (hp : ∀ i, 0 ≤ p i)
    (pos : ∀ T ⊆ S, 0 ≤ poly G p T) : Law V (Finset V) where
  space := S.powerset
  wt := atom G p S
  occ := id
  nonneg := by
    intro T _
    have hn : 0 ≤ mon G p T := by
      unfold mon
      split
      · exact prod_nonneg fun j _ => hp j
      · exact le_rfl
    exact mul_nonneg hn (pos _ (sdiff_subset.trans sdiff_subset))
  unit := by simpa using atom_avoid G p S ∅

variable (S : Finset V) (hp : ∀ i, 0 ≤ p i) (pos : ∀ T ⊆ S, 0 ≤ poly G p T)

theorem extreme_mass (B : Finset V) :
    clearMass (extreme G p S hp pos) B = poly G p (S ∩ B) :=
  atom_avoid G p S B

theorem extreme_hit (i : V) :
    hit (extreme G p S hp pos) i = if i ∈ S then p i else 0 := by
  rw [hit, extreme_mass]
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi, inter_eq_right.2 (singleton_subset_iff.2 hi),
      show ({i} : Finset V) = insert i ∅ by rfl, poly_insert G p (notMem_empty _)]
    simp
  · rw [ite_eq_right hi, disjoint_iff_inter_eq_empty.1 (disjoint_singleton_right.2 hi)]
    simp

theorem extreme_dep : dependency G (extreme G p S hp pos) := by
  intro i B hi hd
  rw [extreme_mass, extreme_mass, extreme_hit]
  by_cases h : i ∈ S
  · rw [ite_eq_left h, show S ∩ insert i B = insert i (S ∩ B) by ext; simp; grind,
      poly_insert G p (show i ∉ S ∩ B by simp [hi]),
      sdiff_eq_self_of_disjoint (hd.mono_left inter_subset_right)]
    ring
  · rw [ite_eq_right h, show S ∩ insert i B = S ∩ B by ext; simp; grind, sub_zero, one_mul]

omit [DecidableEq V] in
theorem poly_congr {q : V → ℝ} {T : Finset V} (h : ∀ j ∈ T, q j = p j) :
    poly G q T = poly G p T := by
  refine sum_congr rfl fun U hu => ?_
  unfold mon
  split
  · exact prod_congr rfl (fun j hj => congrArg Neg.neg (h j (mem_powerset.1 hu hj)))
  · rfl

theorem erase_coord (i : V) (q : V → ℝ) (hq : ∀ j, j ≠ i → q j = p j)
    {T : Finset V} (hi : i ∈ T) :
    poly G q T = poly G p (T.erase i) - q i * poly G p (T.erase i \ G.adj i) := by
  have k := poly_insert G q (notMem_erase i T)
  rw [insert_erase hi] at k
  rw [k, poly_congr G p (T := T.erase i) (fun j hj => hq j (mem_erase.1 hj).1),
    poly_congr G p (T := T.erase i \ G.adj i)
      (fun j hj => hq j (mem_erase.1 (mem_sdiff.1 hj).1).1)]

include hp in
theorem boundary (bad : poly G p S ≤ 0) :
    ∃ U : Finset V, ∃ q : V → ℝ, (∀ i, 0 ≤ q i) ∧ (∀ i, q i ≤ p i) ∧
      (∀ T ⊆ U, 0 ≤ poly G q T) ∧ poly G q U = 0 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∃ T ⊂ S, poly G p T ≤ 0
    · obtain ⟨T,hT,ht⟩ := h
      exact ih T hT ht
    push Not at h
    have hn : S.Nonempty := by
      by_contra! he
      norm_num [he] at bad
    obtain ⟨i,hi⟩ := hn
    let a := poly G p (S.erase i)
    let b := poly G p (S.erase i \ G.adj i)
    have ha : 0 < a := h _ (erase_ssubset hi)
    have hb : 0 < b := h _ (Finset.ssubset_of_subset_of_ssubset sdiff_subset (erase_ssubset hi))
    let q := Function.update p i (a / b)
    have he : q i = a / b := Function.update_self ..
    have hj (j) (hj : j ≠ i) : q j = p j := Function.update_of_ne hj _ _
    have hle : q i ≤ p i := by
      rw [he, div_le_iff₀ hb]
      rw [erase_coord G p i p (by intros; rfl) hi] at bad
      exact sub_nonpos.1 bad
    have hz : poly G q S = 0 := by
      rw [erase_coord G p i q hj hi, he, div_mul_cancel₀ _ hb.ne', sub_self]
    refine ⟨S, q, ?_, ?_, ?_, hz⟩
    · intro j
      by_cases heq : j = i
      · rw [heq, he]; positivity
      · rw [hj j heq]; exact hp _
    · intro j
      by_cases heq : j = i
      · exact heq.symm ▸ hle
      · exact (hj j heq).le
    intro T hT
    rcases eq_or_ssubset_of_subset hT with rfl | ht
    · exact hz.ge
    refine (h T ht).le.trans ?_
    by_cases hit : i ∈ T
    · rw [erase_coord G p i q hj hit, erase_coord G p i p (by intros; rfl) hit]
      have hsub : (T.erase i \ G.adj i) ⊂ S :=
        Finset.ssubset_of_subset_of_ssubset (sdiff_subset.trans (erase_subset ..)) ht
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right hle (h _ hsub).le) _
    · exact (poly_congr G p (fun j hj' => hj j (ne_of_mem_of_not_mem hj' hit))).ge

include hp in
theorem shearerConverse [Fintype V] (bad : poly G p S ≤ 0) :
    ∃ L : Law V (Finset V), dependency G L ∧ (∀ i, hit L i ≤ p i) ∧ clearMass L univ = 0 := by
  obtain ⟨U,q,hq,hle,hpos,hz⟩ := boundary G p S hp bad
  refine ⟨extreme G q U hq hpos, extreme_dep _ _ _ _ _, ?_, ?_⟩
  · intro i
    rw [extreme_hit]
    split
    · exact hle _
    · exact hp _
  · rw [extreme_mass, inter_univ, hz]

include hp in
theorem shearerIff [Fintype V] :
    (∀ T, 0 < poly G p T) ↔
      ∀ L : Law V (Finset V), dependency G L → (∀ i, hit L i ≤ p i) → 0 < clearMass L univ := by
  constructor
  · exact fun h L hd hu => (h _).trans_le (shearerLower G p L hp hd hu h _)
  intro h T
  by_contra! ht
  obtain ⟨L,hd,hu,hz⟩ := shearerConverse G p T hp ht
  exact (h L hd hu).ne hz.symm

include hp in
theorem shearerSharp [Fintype V] (h : ∀ T, 0 ≤ poly G p T) :
    ∃ L : Law V (Finset V), dependency G L ∧ (∀ i, hit L i = p i) ∧
      ∀ S, clearMass L S = poly G p S := by
  refine ⟨extreme G p univ hp (fun T _ => h T), extreme_dep _ _ _ _ _, ?_, ?_⟩
  · intro i; rw [extreme_hit]; simp
  · intro T; rw [extreme_mass, univ_inter]

end ExpandersDiscrepancyAndTucker.Events

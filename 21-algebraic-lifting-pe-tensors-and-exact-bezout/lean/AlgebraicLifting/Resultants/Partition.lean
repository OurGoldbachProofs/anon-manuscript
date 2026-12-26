import AlgebraicLifting.Resultants.Complement

/-! The three disjoint Macaulay blocks and their double overlaps. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Resultants

open MvPolynomial Matrix Finset

variable {d : Fin 3 → ℕ}

/-- The three sets of columns, partitioned by the first divisible pure power. -/
def block (d : Fin 3 → ℕ) (i : Fin 3) : Finset (Rows d) := univ.filter fun s => tag s = i

theorem mem_block {s : Rows d} {i : Fin 3} : s ∈ block d i ↔ tag s = i := by
  simp [block]

theorem partition_cover (d : Fin 3 → ℕ) : univ.biUnion (block d) = univ := by
  ext s
  simp [mem_block]

theorem partition_disjoint (d : Fin 3 → ℕ) : Pairwise (fun i j => Disjoint (block d i) (block d j)) := by
  intro i j hij
  exact disjoint_left.mpr fun _ hi hj => hij ((mem_block.mp hi).symm.trans (mem_block.mp hj))

def pairRow (i j : Fin 3) (s : Layer (critical d) (d i+d j)) : Rows d :=
  ⟨Finsupp.single j (d j) + (Finsupp.single i (d i) + s.val), by
    simp only [mem_layers,map_add,Finsupp.degree_single]
    have := layer_degree s
    omega⟩

theorem pair_left (i j : Fin 3) (s : Layer (critical d) (d i+d j)) :
    d i ≤ (pairRow (d := d) i j s).val i := by
  simp only [pairRow,Finsupp.add_apply,Finsupp.single_eq_same]
  omega

theorem pair_right (i j : Fin 3) (s : Layer (critical d) (d i+d j)) :
    d j ≤ (pairRow (d := d) i j s).val j := by
  simp only [pairRow,Finsupp.add_apply,Finsupp.single_eq_same]
  omega

def overlap : Relations d → Rows d
  | .inl s => pairRow 0 1 s
  | .inr (.inl s) => pairRow 0 2 s
  | .inr (.inr s) => pairRow 1 2 s

theorem overlap_nonreduced (s : Relations d) : nonreduced (overlap s) := by
  rcases s with s|(s|s)
  · exact ⟨0,1,by decide,pair_left _ _ s,pair_right _ _ s⟩
  · exact ⟨0,2,by decide,pair_left _ _ s,pair_right _ _ s⟩
  exact ⟨1,2,by decide,pair_left _ _ s,pair_right _ _ s⟩

theorem pairRow_injective (d : Fin 3 → ℕ) (i j : Fin 3) :
    Function.Injective (pairRow (d := d) i j) := by
  intro s t he
  apply Subtype.ext
  exact add_left_cancel (add_left_cancel (congrArg Subtype.val he))

theorem pairRow_disjoint (hd : ∀ i, 0 < d i) (s : Layer (critical d) (d 0+d 1))
    (t : Layer (critical d) (d 0+d 2)) :
    pairRow (d := d) 0 1 s ≠ pairRow (d := d) 0 2 t := by
  intro e
  apply no_triple hd (pairRow 0 1 s)
  intro i
  fin_cases i
  · exact pair_left _ _ s
  · exact pair_right _ _ s
  rw [e]
  exact pair_right _ _ t

theorem pair12_first (hd : ∀ i, 0 < d i) (s : Layer (critical d) (d 1+d 2)) :
    (pairRow (d := d) 1 2 s).val 0 < d 0 := by
  by_contra! h
  apply no_triple hd (pairRow 1 2 s)
  intro i
  fin_cases i
  · exact h
  · exact pair_left _ _ s
  exact pair_right _ _ s

theorem overlap_injective (hd : ∀ i, 0 < d i) : Function.Injective (overlap (d := d)) := by
  have h (j : Fin 3) (s : Layer (critical d) (d 0 + d j))
      (t : Layer (critical d) (d 1 + d 2)) :
      pairRow (d := d) 0 j s ≠ pairRow (d := d) 1 2 t := by
    intro e
    have hl := pair_left (d := d) 0 j s
    rw [e] at hl
    exact not_le.mpr (pair12_first hd t) hl
  rintro (s|(s|s)) (t|(t|t)) e
  · rw [pairRow_injective d 0 1 e]
  · exact False.elim (pairRow_disjoint hd s t e)
  · exact False.elim (h 1 s t e)
  · exact False.elim (pairRow_disjoint hd t s e.symm)
  · rw [pairRow_injective d 0 2 e]
  · exact False.elim (h 2 s t e)
  · exact False.elim (h 1 t s e.symm)
  · exact False.elim (h 2 t s e.symm)
  rw [pairRow_injective d 1 2 e]

theorem exists_pair {s : Rows d} {i j : Fin 3} (hne : i ≠ j)
    (hi : d i ≤ s.val i) (hj : d j ≤ s.val j) :
    ∃ t, pairRow (d := d) i j t = s := by
  have hle : Finsupp.single j (d j) + Finsupp.single i (d i) ≤ s.val := by
    intro k
    by_cases h : k = j
    · subst k
      simp [hne,hj]
    simp only [Finsupp.add_apply,Finsupp.single_eq_of_ne h,zero_add]
    exact (Finsupp.single_le_iff.mpr hi) k
  obtain ⟨z,hz⟩ := le_iff_exists_add.mp hle
  have he := layer_degree s
  rw [hz,map_add,map_add,Finsupp.degree_single,Finsupp.degree_single] at he
  refine ⟨⟨z,mem_layers.mpr (by omega)⟩,Subtype.ext ?_⟩
  simp only [pairRow,hz,add_assoc]

theorem nonreduced_iff {s : Rows d} : nonreduced s ↔ s ∈ Set.range overlap := by
  constructor
  · rintro ⟨i,j,hne,hi,hj⟩
    have h : (d 0 ≤ s.val 0 ∧ d 1 ≤ s.val 1) ∨ (d 0 ≤ s.val 0 ∧ d 2 ≤ s.val 2) ∨
        (d 1 ≤ s.val 1 ∧ d 2 ≤ s.val 2) := by
      fin_cases i <;> fin_cases j <;> simp_all
    rcases h with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
    · obtain ⟨t,he⟩ := exists_pair (d := d) (s := s) (by decide : (0 : Fin 3) ≠ 1) ha hb
      exact ⟨.inl t,he⟩
    · obtain ⟨t,he⟩ := exists_pair (d := d) (s := s) (by decide : (0 : Fin 3) ≠ 2) ha hb
      exact ⟨.inr (.inl t),he⟩
    obtain ⟨t,he⟩ := exists_pair (d := d) (s := s) (by decide : (1 : Fin 3) ≠ 2) ha hb
    exact ⟨.inr (.inr t),he⟩
  rintro ⟨t,rfl⟩
  exact overlap_nonreduced t

def nonreducedRows (d : Fin 3 → ℕ) : Finset (Rows d) := univ.image overlap

theorem mem_nonreducedRows {s : Rows d} : s ∈ nonreducedRows d ↔ nonreduced s := by
  simp [nonreducedRows,nonreduced_iff,Set.mem_range]

theorem nonreduced_card (hd : ∀ i, 0 < d i) :
    #(nonreducedRows d) = (d 2).choose 2 + ((d 1).choose 2 + (d 0).choose 2) := by
  rw [nonreducedRows,card_image_of_injective _ (overlap_injective hd),card_univ,relations_card hd]

theorem reduced_card (hd : ∀ i, 0 < d i) :
    #(univ \ nonreducedRows d) =
      (critical d + 2).choose 2 - ((d 2).choose 2 + ((d 1).choose 2 + (d 0).choose 2)) := by
  rw [card_sdiff_of_subset (subset_univ _),card_univ,nonreduced_card hd,rows_card]

end AlgebraicLifting.Resultants

import AlgebraicLifting.MultiResV8.BlockLines

/-! Factor selections and the coefficient in the product of degree forms. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResV8

open MvPolynomial Finset MixedVolume MultiResultant 

variable {ι β I K : Type} [Fintype ι] [Fintype β] [Fintype I] [DecidableEq β] [Field K]

abbrev Label (β : Type) := β × ℕ

def multiplicityB (s : Finset (Label β)) (j : β) :=
  ∑ a ∈ s, if a.1 = j then 1 else 0

def labels (d : β → ℕ) : Finset (Label β) :=
  univ.biUnion fun j => (range (d j)).image (fun n => (j,n))

theorem mem_labels (d : β → ℕ) (a : Label β) :
    a ∈ labels d ↔ a.2 < d a.1 := by
  cases a
  simp [labels]

theorem labels_mult (d : β → ℕ) (j : β) : multiplicityB (labels d) j = d j := by
  rw [multiplicityB,← card_filter]
  have he : (labels d).filter (fun a => a.1 = j) =
      (range (d j)).image (fun n => (j,n)) := by
    ext a
    cases a
    simp only [mem_filter,mem_labels,mem_image,mem_range,Prod.mk.injEq]
    aesop
  rw [he,card_image_of_injective _ (by exact fun _ _ h => congrArg Prod.snd h),card_range]

def occupied (S : I → Finset (Label β)) (j : β) := ∑ i, multiplicityB (S i) j

omit [Fintype β] in
theorem singleton_occupied (a : I → Label β) (j : β) :
    occupied (fun i => {a i}) j = blockPowers (fun i => (a i).1) j := by
  simp only [occupied,multiplicityB,sum_singleton,blockPowers_apply,Fintype.card_subtype,card_filter]

omit [Fintype β] in
theorem occupied_split [DecidableEq I] (S : I → Finset (Label β)) (i : I)
    (a : Label β) (ha : a ∈ S i) (j : β) :
    occupied S j =
      occupied (Function.update S i ((S i).erase a)) j + (if a.1 = j then 1 else 0) := by
  unfold occupied
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _
    (fun k => multiplicityB (Function.update S i ((S i).erase a) k) j) (mem_univ i)]
  rw [Function.update_self,sum_congr rfl (show ∀ k ∈ univ.erase i,
      multiplicityB (S k) j = multiplicityB (Function.update S i ((S i).erase a) k) j from
    fun k hk => by rw [Function.update_of_ne (mem_erase.mp hk).1])]
  have h := add_sum_erase _ (fun a : Label β => if a.1 = j then 1 else 0) ha
  unfold multiplicityB
  omega

omit [Fintype β] in
theorem occupied_mono {S T : I → Finset (Label β)} (h : ∀ i, S i ⊆ T i) (j : β) :
    occupied S j ≤ occupied T j :=
  sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (h i) (fun _ _ _ => Nat.zero_le _)

variable [DecidableEq I]

def grid (τ : ι → β) (S : I → Finset (Label β)) : Finset (I → Label β) :=
  (Fintype.piFinset S).filter (fun a => blockPowers (fun i => (a i).1) = blockPowers τ)

omit [Fintype β] in
theorem grid_mem (τ : ι → β) (S : I → Finset (Label β)) (a : I → Label β) :
    a ∈ grid τ S ↔ (∀ i, a i ∈ S i) ∧ blockPowers (fun i => (a i).1) = blockPowers τ := by
  rw [grid,mem_filter,Fintype.mem_piFinset]

omit [Fintype β] in
theorem grid_split (τ : ι → β) (S : I → Finset (Label β)) (i : I)
    (a : Label β) (ha : a ∈ S i) :
    (grid τ (Function.update S i {a})).card +
      (grid τ (Function.update S i ((S i).erase a))).card = (grid τ S).card := by
  let g := grid τ S
  have h (s : Finset (Label β)) (hs : s ⊆ S i) :
      grid τ (Function.update S i s) = g.filter (fun f => f i ∈ s) := by
    ext f
    rw [grid_mem,mem_filter,grid_mem]
    constructor
    · rintro ⟨h,hp⟩
      have hi : f i ∈ s := by simpa using h i
      refine ⟨⟨fun k => ?_, hp⟩, hi⟩
      by_cases hk : k = i
      · subst k; exact hs hi
      simpa [hk] using h k
    rintro ⟨⟨h,hp⟩,hi⟩
    refine ⟨fun k => ?_,hp⟩
    by_cases hk : k = i
    · subst k; simpa using hi
    simpa [hk] using h k
  have h' : g.filter (fun f => f i ∈ (S i).erase a) =
      g.filter (fun f => ¬ f i ∈ ({a} : Finset _)) := by
    ext f
    simp only [mem_filter,mem_erase,mem_singleton]
    exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,((grid_mem _ _ _).mp h.1).1 i⟩⟩
  rw [h _ (singleton_subset_iff.mpr ha),h _ (erase_subset _ _),h',card_filter_add_card_filter_not]

omit [DecidableEq I] in
theorem blockPowers_sum (f : I → β) : ∑ j, blockPowers f j = Fintype.card I := by
  simp only [blockPowers_apply,Fintype.card_subtype,card_filter]
  rw [sum_comm]
  simp

omit [DecidableEq I] in
theorem excess_or_balanced (τ : ι → β) (g : I → β) (hI : Fintype.card ι ≤ Fintype.card I) :
    (∃ j, dimB τ j < blockPowers g j) ∨ blockPowers g = blockPowers τ := by
  classical
  by_cases h : ∃ j, dimB τ j < blockPowers g j
  · exact Or.inl h
  push Not at h
  right
  by_contra he
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (fun e : (⇑(blockPowers g)) = ⇑(blockPowers τ) =>
    he (Finsupp.ext (congrFun e)))
  have hm (k) : blockPowers g k ≤ blockPowers τ k := by
    rw [blockPowers_apply τ]; exact h k
  have hl := sum_lt_sum (fun k _ => hm k) ⟨j,mem_univ _, lt_of_le_of_ne (hm j) hj⟩
  rw [blockPowers_sum,blockPowers_sum] at hl
  exact hI.not_gt hl

theorem grid_empty (τ : ι → β) (S : I → Finset (Label β)) (h : Fintype.card ι < Fintype.card I) :
    grid τ S = ∅ := by
  classical
  refine eq_empty_of_forall_notMem fun a ha => ?_
  have he := ((grid_mem _ _ _).mp ha).2
  apply h.ne
  rw [← blockPowers_sum τ,← he,blockPowers_sum]

theorem grid_size [DecidableEq ι] (τ : ι → β) (d : ι → β → ℕ) :
    (grid τ (fun i => labels (d i))).card = multihomCoeff τ d := by
  let f (a : ι → Label β) (i : ι) := (a i).1
  rw [← mul_one (grid τ (fun i => labels (d i))).card, ← sum_const_nat (s := grid τ (fun i => labels (d i))) (m := 1)
    (f := fun _ => 1) (fun _ _ => rfl),multihomCoeff_assignments]
  rw [← sum_fiberwise_of_maps_to (fun x _ => mem_univ (f x))]
  refine sum_congr rfl fun g _ => ?_
  by_cases h : blockPowers g = blockPowers τ
  · let t (i : ι) := (range (d i (g i))).image fun k => (g i,k)
    have he : (grid τ (fun i => labels (d i))).filter (fun x => f x = g) =
        Fintype.piFinset t := by
      ext a
      rw [mem_filter,grid_mem,Fintype.mem_piFinset]
      constructor
      · rintro ⟨⟨h',_⟩,he⟩ i
        have hi : (a i).1 = g i := congrFun he i
        refine mem_image.mpr ⟨(a i).2,mem_range.mpr ?_,by rw [← hi]⟩
        rw [← hi]
        exact (mem_labels _ _).mp (h' i)
      intro ha
      have hi (i) : (a i).1 = g i := by
        obtain ⟨k,_,he⟩ := mem_image.mp (ha i)
        exact congrArg Prod.fst he.symm
      refine ⟨⟨fun i => ?_,by simp only [hi,h]⟩,funext hi⟩
      obtain ⟨k,hk,he⟩ := mem_image.mp (ha i)
      rw [← he,mem_labels]; exact mem_range.mp hk
    rw [he,ite_eq_left h,sum_const,smul_eq_mul,mul_one,Fintype.card_piFinset]
    exact prod_congr rfl fun i _ => by
      unfold t
      rw [card_image_of_injective _
        (show Function.Injective (fun k : ℕ => (g i,k)) from fun _ _ e => congrArg Prod.snd e),card_range]
  rw [ite_eq_right h]
  exact sum_eq_zero fun a ha => (h (by
    rw [← (mem_filter.mp ha).2]
    exact ((grid_mem _ _ _).mp (mem_filter.mp ha).1).2)).elim

end AlgebraicLifting.MultiResV8

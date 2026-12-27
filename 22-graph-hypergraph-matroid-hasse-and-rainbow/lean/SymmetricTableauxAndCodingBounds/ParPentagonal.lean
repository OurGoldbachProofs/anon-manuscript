module

public import SymmetricTableauxAndCodingBounds.ParFranklin

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section

namespace SymmetricTableauxAndCodingBounds.Franklin


open Finset PowerSeries PowerSeries.WithPiTopology Filter

def distinct (n : ℕ) : Finset (List ℕ) :=
  (((Icc 1 n).powerset).image fun s => s.sort (· ≥ ·)).filter fun l => n = l.sum

lemma mem_distinct {n : ℕ} {l : List ℕ} :
    l ∈ distinct n ↔ Desc l ∧ n = l.sum := by
  rw [distinct,mem_filter]
  refine ⟨?_,?_⟩
  · rintro ⟨h,hs⟩
    obtain ⟨s,hs',rfl⟩ := mem_image.mp h
    refine ⟨⟨s.sortedGT_sort.pairwise,fun x hx => ?_⟩,hs⟩
    exact (mem_Icc.mp (mem_powerset.mp hs' (mem_sort _ |>.mp hx))).1
  · rintro ⟨h,hs⟩
    refine ⟨mem_image.mpr ⟨l.toFinset,mem_powerset.mpr ?_,
      (List.toFinset_sort _ h.1.nodup).mpr (h.1.imp (fun e => le_of_lt e))⟩,hs⟩
    intro x hx
    have hm := List.mem_toFinset.mp hx
    exact mem_Icc.mpr ⟨h.2 _ hm, hs ▸ List.le_sum_of_mem hm⟩

lemma exception_sum (m : ℤ) : (exception m).sum = pentagonal m := by
  have eq := two_mul_natCast_pentagonal m
  have hs := stair_sum (m.natAbs + if m < 0 then 1 else 0) m.natAbs
  unfold exception
  zify at hs ⊢
  by_cases hn : m < 0
  · simp only [hn, ↓reduceIte, abs_of_neg hn] at hs
    simp only [hn, ↓reduceIte]
    linarith
  · simp only [hn, ↓reduceIte, Nat.add_zero, abs_of_nonneg (le_of_not_gt hn)] at hs
    simp only [hn, ↓reduceIte, Nat.add_zero]
    linarith

lemma exception_mem (m : ℤ) : exception m ∈ distinct (pentagonal m) := by
  rw [mem_distinct]
  refine ⟨?_,(exception_sum m).symm⟩
  by_cases h : m = 0
  · subst m; simp [exception,staircase,Desc]
  have : 0 < m.natAbs := Int.natAbs_pos.mpr h
  simpa only [exception,List.append_nil] using
    stair_desc (y:=m.natAbs + if m < 0 then 1 else 0) (by omega)
      (t:=[]) (by simp [Desc]) (by simp) m.natAbs

lemma fixed_iff {l : List ℕ} (hl : Desc l) :
    mate l = l ↔ ∃ m, l = exception m := by
  refine ⟨fun he => ?_, ?_⟩
  · rcases (involution hl).2.2.2 with h|h
    · exact h
    rw [he] at h
    exact False.elim ((show sign l ≠ 0 by unfold sign; positivity) (by omega))
  · rintro ⟨m,rfl⟩
    exact exception_fixed _

lemma cancel (n : ℕ) : ∑ l ∈ distinct n with ¬ mate l = l, sign l = 0 := by
  have info : ∀ l ∈ (distinct n).filter (fun l => ¬ mate l = l),
      mate l ∈ distinct n ∧ mate (mate l) = l ∧ sign l + sign (mate l) = 0 := by
    intro l hl
    obtain ⟨hm,hne⟩ := mem_filter.mp hl
    obtain ⟨hd,hs⟩ := mem_distinct.mp hm
    obtain ⟨hd',hs',hi,he⟩ := involution hd
    exact ⟨mem_distinct.mpr ⟨hd',hs.trans hs'.symm⟩,hi,
      he.resolve_left (fun h => hne ((fixed_iff hd).mpr h))⟩
  refine sum_involution (fun l _ => mate l) (fun l h => (info l h).2.2)
    (fun _ h _ => (mem_filter.mp h).2) ?_ (fun l h => (info l h).2.1)
  intro l h
  exact mem_filter.mpr ⟨(info l h).1,fun he => (mem_filter.mp h).2 (he.symm.trans (info l h).2.1)⟩

theorem signed_sum (n : ℕ) :
    ∑ l ∈ distinct n, sign l = coeff n (pentagonalSeries ℤ) := by
  rw [← sum_filter_add_sum_filter_not _ (fun l => mate l = l), cancel, add_zero]
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨m,rfl⟩ := h
    rw [sum_eq_single_of_mem (exception m) ((mem_filter (p:=fun x => mate x = x)).mpr ⟨exception_mem m,exception_fixed m⟩)]
    · simp [sign,exception]
    · intro l hl hne
      obtain ⟨hm,he⟩ := mem_filter.mp hl
      obtain ⟨hd,hs⟩ := mem_distinct.mp hm
      obtain ⟨j,rfl⟩ := (fixed_iff hd).mp he
      rw [exception_sum, pentagonal_inj] at hs
      exact False.elim (hne (congrArg exception hs.symm))
  · rw [coeff_pentagonalSeries_eq_zero _ h]
    apply sum_eq_zero
    intro l hl
    obtain ⟨hm,he⟩ := mem_filter.mp hl
    obtain ⟨hd,hs⟩ := mem_distinct.mp hm
    obtain ⟨j,rfl⟩ := (fixed_iff hd).mp he
    exact False.elim (h ⟨j,(exception_sum j).symm.trans hs.symm⟩)

lemma sort_sum (s : Finset ℕ) : (s.sort (· ≥ ·)).sum = ∑ x ∈ s, x := by
  simpa using (List.sum_toFinset id (s.sort_nodup (· ≥ ·))).symm

theorem truncate {n d : ℕ} (hd : n ≤ d) :
    coeff n (∏ i ∈ range d, (1 - X^(i+1) : ℤ⟦X⟧)) = coeff n (pentagonalSeries ℤ) := by
  rw [← signed_sum]
  have he : ∏ i ∈ range d, (1 - X^(i+1) : ℤ⟦X⟧) =
      ∏ i ∈ Icc 1 d, (1 - X^i : ℤ⟦X⟧) := by
    rw [← Ico_add_one_right_eq_Icc,prod_Ico_eq_prod_range]
    simp [Nat.add_comm]
  rw [he,prod_sub,map_sum]
  simp only [prod_const_one,mul_one,prod_pow_eq_pow_sum _ (fun i => i) X]
  have term (s : Finset ℕ) :
      coeff n ((-1 : ℤ⟦X⟧)^s.card * X^(∑ x ∈ s,x)) =
      if n = ∑ x ∈ s,x then (-1 : ℤ)^s.card else 0 := by
    simpa using coeff_C_mul_X_pow ((-1 : ℤ)^s.card) (∑ x ∈ s,x) n
  simp only [term, ← sum_filter]
  refine sum_bij (fun s _ => s.sort (· ≥ ·)) ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨hm,he'⟩ := mem_filter.mp hs
    refine mem_distinct.mpr ⟨⟨s.sortedGT_sort.pairwise,fun x hx => ?_⟩,
      he'.trans (sort_sum s).symm⟩
    exact (mem_Icc.mp (mem_powerset.mp hm (mem_sort _ |>.mp hx))).1
  · intro s hs t ht h
    simpa using congrArg List.toFinset h
  · intro l hl
    obtain ⟨hl',hs⟩ := mem_distinct.mp hl
    refine ⟨l.toFinset,mem_filter.mpr ⟨mem_powerset.mpr ?_,?_⟩,
      (List.toFinset_sort _ hl'.1.nodup).mpr (hl'.1.imp (fun e => le_of_lt e))⟩
    · intro z hz
      have hm := List.mem_toFinset.mp hz
      exact mem_Icc.mpr ⟨hl'.2 z hm,(List.le_sum_of_mem hm).trans (hs ▸ hd)⟩
    · simpa [hs] using List.sum_toFinset id hl'.1.nodup |>.symm
  · intro s hs
    simp [sign]

theorem pentagonal_product :
    ∏' i : ℕ, (1 - X^(i+1) : ℤ⟦X⟧) =
      ∑' m : ℤ, (Int.negOnePow m : ℤ⟦X⟧)*X^(pentagonal m) := by
  rw [← pentagonalSeries_eq_tsum]
  refine tendsto_nhds_unique (multipliable_one_sub_X_pow ℤ).hasProd.tendsto_prod_nat ?_
  rw [tendsto_iff_coeff_tendsto]
  intro n
  exact tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono fun _ hd => (truncate hd).symm)

end SymmetricTableauxAndCodingBounds.Franklin

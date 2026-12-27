module

public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Set Matroid
namespace StructuralGraphsAndMatroidFlow
namespace Edmonds
variable {α : Type*} {M N : Matroid α} {I : Set α}

/-- The outside vertices reached after exactly n pairs of exchange arcs. -/
noncomputable def layer (M N : Matroid α) (I : Set α) : ℕ → Set α :=
  Nat.rec (motive := fun _ => Set α) (M.E \ M.closure I)
    (fun _ R => {z ∈ M.E \ I | ∃ x ∈ R, ∃ y ∈ I,
      x ∉ N.closure (I \ {y}) ∧ z ∉ M.closure (I \ {y})})

lemma layer_zero : layer M N I 0 = M.E \ M.closure I := rfl

lemma layer_succ (n : ℕ) :
    layer M N I (n+1) = {z ∈ M.E \ I | ∃ x ∈ layer M N I n, ∃ y ∈ I,
      x ∉ N.closure (I \ {y}) ∧ z ∉ M.closure (I \ {y})} := rfl

lemma layer_out {x : α} {n : ℕ} (hi : M.Indep I) (h : x ∈ layer M N I n) :
    x ∈ M.E \ I := by
  cases n with
  | zero =>
    rw [layer_zero] at h
    exact ⟨h.1, fun hx => h.2 (M.mem_closure_of_mem hx hi.subset_ground)⟩
  | succ n =>
    rw [layer_succ] at h
    exact h.1

lemma shortestPath {n : ℕ} {z : α} (hz : z ∈ layer M N I n)
    (hm : ∀ k, z ∈ layer M N I k → n ≤ k) :
    ∃ x y : ℕ → α, x n = z ∧
      (∀ i ≤ n, x i ∈ layer M N I i ∧ ∀ k, x i ∈ layer M N I k → i ≤ k) ∧
      ∀ i < n, y i ∈ I ∧ x i ∉ N.closure (I \ {y i}) ∧
        x (i + 1) ∉ M.closure (I \ {y i}) := by
  induction n generalizing z with
  | zero =>
    refine ⟨fun _ => z, fun _ => z, rfl, ?_, by simp⟩
    intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact ⟨hz, hm⟩
  | succ n ih =>
    obtain ⟨ho, a, ha, b, hb, hab, hbz⟩ := show z ∈ M.E \ I ∧
        ∃ x ∈ layer M N I n, ∃ y ∈ I,
          x ∉ N.closure (I \ {y}) ∧ z ∉ M.closure (I \ {y}) by
      simpa only [layer_succ, mem_ofPred_eq] using hz
    have hma : ∀ k, a ∈ layer M N I k → n ≤ k := by
      intro k hk
      apply Nat.le_of_succ_le_succ
      apply hm
      rw [layer_succ]
      exact ⟨ho, a, hk, b, hb, hab, hbz⟩
    obtain ⟨x, y, hx, hl, hp⟩ := ih ha hma
    refine ⟨fun i => if i ≤ n then x i else z, fun i => if i < n then y i else b,
      by simp, ?_, ?_⟩
    · intro i hi
      by_cases h : i ≤ n
      · simpa only [ite_eq_left h] using hl i h
      · obtain rfl : i = n + 1 := by omega
        simpa only [ite_eq_right h] using And.intro hz hm
    · intro i hi
      by_cases h : i < n
      · simpa only [ite_eq_left h, ite_eq_left h.le, ite_eq_left (show i + 1 ≤ n from h)] using hp i h
      · obtain rfl : i = n := by omega
        simp only [lt_self_iff_false, ↓reduceIte, le_refl, Nat.not_succ_le_self, hx]
        exact ⟨hb, hab, hbz⟩

/-- Triangular exchange. Peel an index of least weight. -/
lemma triangular {B : Set α} {x : ℕ → α} (hB : M.Indep B)
    (s : Finset ℕ) (w : ℕ → ℕ) (hx : ∀ i ∈ s, x i ∈ M.E)
    (pivot : ∀ i ∈ s, ∃ K, x i ∉ M.closure K ∧ B ⊆ M.closure K ∧
      ∀ j ∈ s, i ≠ j → w i ≤ w j → x j ∈ M.closure K) :
    M.Indep (B ∪ x '' (s : Set ℕ)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using hB
    obtain ⟨i, hi, hmin⟩ := s.exists_min_image w hs
    obtain ⟨K, hK, hBK, hrest⟩ := pivot i hi
    have sub := Finset.erase_subset i s
    have ih' := ih _ (Finset.erase_ssubset hi) (fun j hj => hx j (sub hj)) (by
      intro j hj
      obtain ⟨L, hL, hBL, hr⟩ := pivot j (sub hj)
      exact ⟨L, hL, hBL, fun k hk => hr k (sub hk)⟩)
    have sub' : B ∪ x '' (↑(s.erase i) : Set ℕ) ⊆ M.closure K := by
      refine union_subset hBK ?_
      rintro _ ⟨j, hj, rfl⟩
      exact hrest j (sub hj) (Ne.symm (Finset.mem_erase.mp hj).1) (hmin j (sub hj))
    have hx' := ih'.insert_indep_iff.mpr
      (Or.inl ⟨hx i hi, fun h => hK (closure_subset_closure_of_subset_closure sub' h)⟩)
    rw [← union_insert, ← image_insert_eq, ← Finset.coe_insert, Finset.insert_erase hi] at hx'
    exact hx'

/-- The shortest source-to-sink path increases the common set. -/
theorem augment [Finite α] (hE : M.E = N.E) (hi : M.Indep I)
    (hr : ∃ n, ∃ z ∈ layer M N I n, z ∉ N.closure I) (hn : N.Indep I) :
    ∃ J, M.Indep J ∧ N.Indep J ∧ I.ncard < J.ncard := by
  classical
  let n := Nat.find hr
  obtain ⟨z, hz, ho⟩ := Nat.find_spec hr
  obtain ⟨x, y, heq, hd, hs⟩ := shortestPath hz (fun k hk => Nat.find_min' hr ⟨z, hk, ho⟩)
  have hout (i : ℕ) (hi' : i ≤ n) : x i ∈ M.E \ I := layer_out hi (hd i hi').1
  have hinj : InjOn x (Iic n) := by
    intro i hi' j hj hij
    exact le_antisymm ((hd i hi').2 j (hij.symm ▸ (hd j hj).1 : x i ∈ layer M N I j))
      ((hd j hj).2 i (hij ▸ (hd i hi').1 : x j ∈ layer M N I i))
  let B := I \ y '' Iio n
  have hb (i : ℕ) (hi' : i < n) : B ⊆ I \ {y i} := by
    rintro a ⟨ha, ha'⟩
    exact ⟨ha, fun h => ha' ⟨i, hi', (show a = y i from h).symm⟩⟩
  have ho' (j : ℕ) (hj : j ≤ n) (hj' : 0 < j) : x j ∈ M.closure I := by
    by_contra h
    exact hj'.not_ge ((hd j hj).2 0 (by rw [layer_zero]; exact ⟨(hout j hj).1, h⟩))
  refine ⟨B ∪ x '' Iic n, ?_, ?_, ?_⟩
  · rw [← Finset.coe_Iic]
    apply triangular (hi.sdiff _) _ id
      (fun i h => (hout i (Finset.mem_Iic.mp h)).1)
    intro i hi'
    have hi'' := Finset.mem_Iic.mp hi'
    cases i with
    | zero =>
      have hh := (hd 0 hi'').1
      rw [layer_zero] at hh
      exact ⟨I, hh.2, M.subset_closure_of_subset sdiff_subset hi.subset_ground,
        fun j hj hij _ => ho' j (Finset.mem_Iic.mp hj) (Nat.pos_of_ne_zero hij.symm)⟩
    | succ i =>
      refine ⟨I \ {y i}, (hs i hi'').2.2,
        M.subset_closure_of_subset (hb i hi'') (sdiff_subset.trans hi.subset_ground), ?_⟩
      intro j hj hij hle
      change i + 1 ≤ j at hle
      by_contra h
      have hj' := Finset.mem_Iic.mp hj
      have he := (hd j hj').2 (i+1) (by
        rw [layer_succ]
        exact ⟨hout j hj', x i, (hd i (by omega)).1, y i, (hs i hi'').1,
          (hs i hi'').2.1, h⟩)
      omega
  · rw [← Finset.coe_Iic]
    apply triangular (hn.sdiff _) _ (fun i => n-i)
      (fun i h => hE ▸ (hout i (Finset.mem_Iic.mp h)).1)
    intro i hi'
    have hi'' := Finset.mem_Iic.mp hi'
    rcases hi''.eq_or_lt with rfl | hil
    · refine ⟨I, heq.symm ▸ ho, N.subset_closure_of_subset sdiff_subset hn.subset_ground, ?_⟩
      intro j hj hij _
      by_contra h
      have hj' := Finset.mem_Iic.mp hj
      have hmin := Nat.find_min' hr ⟨x j, (hd j hj').1, h⟩
      omega
    · refine ⟨I \ {y i}, (hs i hil).2.1,
        N.subset_closure_of_subset (hb i hil) (sdiff_subset.trans hn.subset_ground), ?_⟩
      intro j hj hij hle
      by_contra h
      have hj' := Finset.mem_Iic.mp hj
      have he := (hd (i+1) hil).2 (j+1) (by
        rw [layer_succ]
        exact ⟨hout (i+1) hil, x j, (hd j hj').1, y i, (hs i hil).1, h, (hs i hil).2.2⟩)
      omega
  · have hdis : Disjoint B (x '' Iic n) := by
      rw [disjoint_left]
      rintro _ hb' ⟨i, hi', rfl⟩
      exact (hout i hi').2 hb'.1
    rw [ncard_union_eq hdis, hinj.ncard_image, ncard_Iic_nat]
    have ht : (y '' Iio n).ncard ≤ n := by
      simpa using (ncard_image_le (f := y) (finite_Iio n))
    have hls : I.ncard ≤ B.ncard + (y '' Iio n).ncard := ncard_le_ncard_sdiff_add_ncard _ _
    omega

end Edmonds
end StructuralGraphsAndMatroidFlow


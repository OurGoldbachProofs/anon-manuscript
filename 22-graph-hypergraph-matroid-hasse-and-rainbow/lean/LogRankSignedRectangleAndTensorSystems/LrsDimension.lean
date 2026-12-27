import LogRankSignedRectangleAndTensorSystems.LrsRankRecursion
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Nat.Choose.Bounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y I : Type} {M : Matrix X Y ℝ} {t : ℕ}

theorem hereditary_transpose (h : Hereditary M t) : Hereditary M.transpose t := by
  intro A B
  obtain ⟨a,b,hab,v,hv⟩ := h B A
  exact ⟨b,a,by rw [mul_comm, mul_comm b.card]; exact hab,v,fun _ hi _ hj => hv _ hj _ hi⟩

-- A shattered row set contains a copy of the full membership table.
-- Every constant rectangle in this copy has at most one column's worth
-- of entries per subset, on average.
theorem trace_bound [Fintype Y] [DecidableEq I] (h : Hereditary M t)
    (g : I → X) (hg : Function.Injective g) (code : Y → Finset I)
    (hc : ∀ y j, j ∈ code y ↔ M (g j) y = 1) {s : Finset I}
    (hs : (Finset.univ.image code).Shatters s) : s.card ≤ 2^t := by
  classical
  have pick (u : ↥s.powerset) : ∃ y, s ∩ code y = u.val := by
    obtain ⟨c,hc',he⟩ := hs (Finset.mem_powerset.mp u.property)
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hc'
    exact ⟨y,he⟩
  choose p hp using pick
  have ip : Function.Injective p := by
    intro i j e
    apply Subtype.ext
    rw [← hp i, ← hp j, e]
  obtain ⟨a,ha,b,hb,area,v,hv⟩ := lift_large (h (s.image g) (Finset.univ.image p))
  rw [Finset.card_image_of_injective _ hg, Finset.card_image_of_injective _ ip,
    Finset.card_univ, Fintype.card_coe, Finset.card_powerset] at area
  let d := s.filter fun j => g j ∉ a
  have ed : d.image g = (s.image g) \ a := by
    ext x
    simp only [d, Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨i,⟨hi,ne⟩,rfl⟩
      exact ⟨⟨i,hi,rfl⟩,ne⟩
    · rintro ⟨⟨i,hi,rfl⟩,ne⟩
      exact ⟨i,⟨hi,ne⟩,rfl⟩
  have size : d.card + a.card = s.card := by
    rw [← Finset.card_image_of_injective d hg, ed, Finset.card_sdiff_of_subset ha,
      Nat.sub_add_cancel (Finset.card_le_card ha), Finset.card_image_of_injective _ hg]
  let f : ↥b → ↥d.powerset := fun y =>
    ⟨d ∩ code y.val, Finset.mem_powerset.mpr Finset.inter_subset_left⟩
  have inj : Function.Injective f := by
    rintro ⟨y,hy⟩ ⟨z,hz⟩ e
    have eq : d ∩ code y = d ∩ code z := congrArg Subtype.val e
    have es : s ∩ code y = s ∩ code z := by
      ext j
      simp only [Finset.mem_inter]
      by_cases hj : g j ∈ a
      · rw [hc, hc, hv _ hj _ hy, hv _ hj _ hz]
      · have h' := Finset.ext_iff.mp eq j
        simpa only [d, Finset.mem_inter, Finset.mem_filter, hj, not_false_eq_true,
          and_true] using h'
    obtain ⟨u,_,eu⟩ := Finset.mem_image.mp (hb hy)
    obtain ⟨w,_,ew⟩ := Finset.mem_image.mp (hb hz)
    rw [← eu, ← ew, hp, hp] at es
    exact Subtype.ext (eu.symm.trans ((congrArg p (Subtype.ext es)).trans ew))
  have small := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe, Fintype.card_coe, Finset.card_powerset] at small
  have cap : a.card * b.card ≤ 2^s.card := by
    rw [← size, add_comm, pow_add]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le small
  exact Nat.le_of_mul_le_mul_right (area.trans (Nat.mul_le_mul_left _ cap)) (by positivity)

end LogRankSignedRectangleAndTensorSystems

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y I : Type} {M : Matrix X Y ℝ} {t : ℕ}

theorem code_count [Fintype I] [DecidableEq I] {F : Finset (Finset I)}
    (h : F.vcDim ≤ 2^t) :
    F.card ≤ (2^(2^t))^(Nat.clog 2 (Fintype.card I)+1) := by
  let r := Fintype.card I
  let m := Nat.clog 2 r
  have aux (k : ℕ) (hk : k ∈ Finset.Iic F.vcDim) : r.choose k ≤ (2^m)^(2^t) := by
    apply (Nat.choose_le_pow _ _).trans
    exact (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) r) k).trans
      (Nat.pow_le_pow_right (by positivity) ((Finset.mem_Iic.mp hk).trans h))
  apply F.card_le_card_shatterer.trans
  apply Finset.card_shatterer_le_sum_vcDim.trans
  apply (Finset.sum_le_card_nsmul _ _ _ aux).trans
  rw [Nat.card_Iic, smul_eq_mul]
  have h' : F.vcDim + 1 ≤ 2^(2^t) :=
    (Nat.succ_le_succ h).trans (Nat.lt_two_pow_self)
  apply (Nat.mul_le_mul_right _ h').trans_eq
  change 2^(2^t) * (2^m)^(2^t) = (2^(2^t))^(m+1)
  rw [pow_succ, mul_comm, ← pow_mul, ← pow_mul, Nat.mul_comm m]

theorem hereditary_col_count [Fintype X] [Fintype Y] (h : Binary M)
    (large : Hereditary M t) :
    Nat.card (Set.range M.col) ≤ (2^(2^t))^(Nat.clog 2 M.rank+1) := by
  classical
  obtain ⟨R,hR,hr,hli⟩ := exists_linearIndependent ℝ (Set.range M.row)
  let := ((Set.finite_range M.row).subset hR).fintype
  let := (Set.finite_range M.col).fintype
  have dim : Fintype.card R = M.rank := by
    rw [← finrank_span_eq_card hli, Matrix.rank_eq_finrank_span_row, ← hr, Subtype.range_val]
  have selectRow (f : R) : ∃ x, M.row x = f.val := hR f.property
  choose g hg using selectRow
  have inj : Function.Injective g := by
    intro i j eq
    apply Subtype.ext
    rw [← hg i, ← hg j, eq]
  let code := fun (y : Y) => Finset.univ.filter fun f : R => f.val y = 1
  have hc (y : Y) (j : R) : j ∈ code y ↔ M (g j) y = 1 := by
    change _ ↔ M.row (g j) y = 1
    rw [hg]
    simp [code]
  let F := Finset.univ.image code
  have small : F.vcDim ≤ 2^t :=
    Finset.sup_le fun _ hs => trace_bound large g inj code hc (Finset.mem_shatterer.mp hs)
  have rep (c : Set.range M.col) : ∃ y, M.col y = c.val := c.property
  choose p hp using rep
  let enc : Set.range M.col → ↥F := fun c =>
    ⟨code (p c),Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hi : Function.Injective enc := by
    intro a b e
    apply Subtype.ext
    rw [← hp a, ← hp b]
    ext x
    have eq : ∀ f ∈ R, ∑ i ∈ ({p a} : Finset Y), f i = ∑ i ∈ ({p b} : Finset Y), f i := by
      intro f hf
      have he : code (p a) = code (p b) := congrArg Subtype.val e
      have iff := Finset.ext_iff.mp he ⟨f,hf⟩
      simp only [code, Finset.mem_filter, Finset.mem_univ, true_and] at iff
      obtain ⟨u,rfl⟩ := hR hf
      simp only [Finset.sum_singleton, Matrix.row_apply] at iff ⊢
      rcases h u (p a) with h1|h1 <;> rcases h u (p b) with h2|h2 <;>
        simp [h1,h2] at iff ⊢
    simpa using row_sum_test _ _ hr eq x
  have bound := Fintype.card_le_of_injective enc hi
  rw [Fintype.card_coe] at bound
  rw [Nat.card_eq_fintype_card, ← dim]
  exact bound.trans (code_count small)

theorem hereditary_row_count [Fintype X] [Fintype Y] (h : Binary M)
    (large : Hereditary M t) :
    Nat.card (Set.range M.row) ≤ (2^(2^t))^(Nat.clog 2 M.rank+1) := by
  simpa only [Matrix.col_transpose, Matrix.rank_transpose] using
    hereditary_col_count (M := M.transpose) (fun i j => h j i) (hereditary_transpose large)

end LogRankSignedRectangleAndTensorSystems

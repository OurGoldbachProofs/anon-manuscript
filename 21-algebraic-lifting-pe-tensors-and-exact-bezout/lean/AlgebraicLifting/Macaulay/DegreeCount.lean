import AlgebraicLifting.Macaulay.Matrix

/-! Coordinates of reduced monomials in one coefficient block. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Macaulay
open MvPolynomial Finset Matrix
variable {n : ℕ} {d : Fin n → ℕ}

abbrev ReducedBlock (d : Fin n → ℕ) (i : Fin n) :=
  {s : {s : Rows d // ¬nonreduced s} // first 1 s.val = i}

abbrev ExponentBox (d : Fin n → ℕ) (i : Fin n) :=
  (j : ↥(univ.erase i)) → Fin (d j)

variable {i : Fin n}

theorem reduced_small (s : ReducedBlock d i) (j : ↥(univ.erase i)) :
    s.val.val.val j < d j := by
  have hi : i ∈ hits s.val.val := (congrArg (fun k => k ∈ hits s.val.val) s.property).mp (first_mem 1 s.val.val)
  by_contra! h
  exact s.val.property ((nonreduced_iff _).mpr
    ⟨_,_,(mem_erase.mp j.property).1,h,hit.mp hi⟩)

def reducedExponents (s : ReducedBlock d i) : ExponentBox d i :=
  fun j => ⟨s.val.val.val j,reduced_small s j⟩

theorem reduced_injective (d : Fin n → ℕ) (i : Fin n) :
    Function.Injective (reducedExponents (d := d) (i := i)) := by
  intro s t h
  have he (j : Fin n) (hj : j ≠ i) : s.val.val.val j = t.val.val.val j :=
    congrArg Fin.val (congrFun h ⟨j,mem_erase_of_ne_of_mem hj (mem_univ _)⟩)
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  ext j
  by_cases hj : j = i
  · subst j
    have hs := layer_degree s.val.val
    have ht := layer_degree t.val.val
    rw [add_zero,Finsupp.degree_eq_sum,← add_sum_erase _ _ (mem_univ i)] at hs ht
    have hsum : ∑ k ∈ univ.erase i, s.val.val.val k = ∑ k ∈ univ.erase i, t.val.val.val k :=
      sum_congr rfl fun k hk => he k (mem_erase.mp hk).1
    rw [hsum] at hs
    exact Nat.add_right_cancel (hs.trans ht.symm)
  exact he j hj

theorem exponent_budget (hd : ∀ j, 0 < d j) (a : ExponentBox d i) :
    d i + (∑ j, (a j).val) ≤ critical d := by
  have h : ∑ j, (a j).val ≤ ∑ j : ↥(univ.erase i), (d j - 1) :=
    sum_le_sum fun j _ => Nat.le_sub_one_of_lt (a j).isLt
  have h' := h.trans_eq (sum_finset_coe (fun j => d j - 1) (univ.erase i))
  rw [critical,← add_sum_erase _ _ (mem_univ i)]
  have := hd i
  omega

theorem reduced_surjective (hd : ∀ j, 0 < d j) (i : Fin n) :
    Function.Surjective (reducedExponents (d := d) (i := i)) := by
  intro a
  let T := univ.erase i
  let k := critical d - ∑ j, (a j).val
  let b : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm
    (fun j => if hj : j ∈ T then (a ⟨j,hj⟩).val else k)
  have hi : b i = k := by simp [b,T]
  have hj (j : Fin n) (hj : j ∈ T) : b j = (a ⟨j,hj⟩).val := by simp [b,hj]
  have hk := exponent_budget hd a
  have hb : b.degree + 0 = critical d := by
    rw [add_zero,Finsupp.degree_eq_sum,← add_sum_erase _ _ (mem_univ i),hi,
      ← sum_finset_coe]
    have he : ∑ j : ↥T, b j = ∑ j, (a j).val := sum_congr rfl fun j _ => hj _ j.property
    exact (congrArg (fun z => k + z) he).trans (Nat.sub_add_cancel ((Nat.le_add_left _ _).trans hk))
  let s : Rows d := ⟨b,mem_layers.mpr hb⟩
  have hu (j : Fin n) (h : d j ≤ s.val j) : j = i := by
    by_contra he
    have hm : j ∈ T := mem_erase_of_ne_of_mem he (mem_univ _)
    change d j ≤ b j at h
    rw [hj _ hm] at h
    exact (a ⟨j,hm⟩).isLt.not_ge h
  have hn : ¬nonreduced s := by
    rw [nonreduced_iff]
    rintro ⟨j,l,hjl,hj',hl⟩
    exact hjl ((hu _ hj').trans (hu _ hl).symm)
  refine ⟨⟨⟨s,hn⟩,hu _ (hit.mp (first_mem 1 s))⟩,?_⟩
  funext j
  exact Fin.ext (hj _ j.property)

/-- Each monomial with precisely one divisor from the distinguished powers
is parametrized freely by the exponents at the other coordinates. -/
theorem reduced_card (hd : ∀ j, 0 < d j) (i : Fin n) :
    Fintype.card (ReducedBlock d i) = ∏ j ∈ univ.erase i, d j := by
  have he : Function.Bijective (reducedExponents (d := d) (i := i)) :=
    ⟨reduced_injective d i,reduced_surjective hd i⟩
  rw [Fintype.card_of_bijective he,Fintype.card_pi]
  simp only [Fintype.card_fin]
  exact prod_finset_coe d _

theorem block_size_add (hd : ∀ j, 0 < d j) (i : Fin n) :
    (∑ t : Rows d, if first 1 t = i then 1 else 0) =
      (∑ t : {s : Rows d // nonreduced s}, if first 1 t.val = i then 1 else 0) +
        ∏ j ∈ univ.erase i, d j := by
  rw [← Fintype.sum_subtype_add_sum_subtype nonreduced,← reduced_card hd i]
  apply congrArg (fun z : ℕ => _ + z)
  rw [sum_boole,Nat.cast_id]
  exact (Fintype.card_subtype _).symm

end AlgebraicLifting.Macaulay

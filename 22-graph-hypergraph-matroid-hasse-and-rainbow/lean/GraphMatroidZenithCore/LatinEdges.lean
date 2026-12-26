import GraphMatroidZenithCore.LatinAffine

/-! An exact change of variables on every residual board. -/

noncomputable section
namespace GraphMatroidZenith
open Finset MvPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def latinMask (s : Finset (ι × ι)) : LatinBoard ι :=
  Finsupp.equivFunOnFinite.symm (fun e => if e ∈ s then 1 else 0)

theorem latinMask_apply (s : Finset (ι × ι)) (e : ι × ι) :
    latinMask s e = if e ∈ s then 1 else 0 := by simp [latinMask]

theorem latinMask_support (s : Finset (ι × ι)) : (latinMask s).support = s := by
  ext e
  simp [Finsupp.mem_support_iff,latinMask_apply]

theorem latinMask_sum {L : LatinBoard ι} (h : ∀ e, L e ≤ 1) {s : Finset (ι × ι)}
    (hs : s ⊆ L.support) : latinMask s + latinMask (L.support \ s) = L := by
  ext e
  specialize h e
  simp only [Finsupp.add_apply, latinMask_apply, mem_sdiff, Finsupp.mem_support_iff]
  by_cases he : e ∈ s
  · have ht := Finsupp.mem_support_iff.mp (hs he)
    simp [he, show L e = 1 by omega]
  · by_cases ht : L e = 0
    · simp [he,ht]
    · simp [he,show L e = 1 by omega]

theorem latinMask_prod {R : Type*} [CommMonoid R] (f : ι × ι → R)
    (s : Finset (ι × ι)) : ∏ e, f e ^ latinMask s e = ∏ e ∈ s, f e := by
  simp only [latinMask_apply,pow_ite,pow_one,pow_zero]
  rw [← prod_filter]
  simp

theorem latinMask_left (x : ι → MvPolynomial (ι ⊕ ι) ℤ) (s : Finset (ι × ι)) :
    (∏ i, x i ^ latinDeg (latinMask s) i) = ∏ e ∈ s, x e.1 := by
  rw [← latinMask_prod (fun e => x e.1), Fintype.prod_prod_type]
  simp only [latinDeg,prod_pow_eq_pow_sum]

theorem latinMask_right (x : ι → MvPolynomial (ι ⊕ ι) ℤ) (s : Finset (ι × ι)) :
    (∏ j, x j ^ latinCol (latinMask s) j) = ∏ e ∈ s, x e.2 := by
  rw [← latinMask_prod (fun e => x e.2), Fintype.prod_prod_type, prod_comm]
  simp only [latinCol,prod_pow_eq_pow_sum]

theorem latinEdgeSum {L : LatinBoard ι} (h : ∀ e, L e ≤ 1) (s : ℤ) (b : ι) :
    (∑ t ∈ antidiagonal L, latinEdgeProd s b t.1 t.2) =
      ∏ e ∈ L.support, (latinRx s e.1 + latinRy s b e.2) := by
  rw [Finset.prod_add]
  symm
  apply sum_bij (fun z _ => (latinMask z,latinMask (L.support \ z)))
  · intro z hz
    exact mem_antidiagonal.mpr (latinMask_sum h (mem_powerset.mp hz))
  · intro x _ y _ he
    simpa only [latinMask_support] using congrArg Finsupp.support (Prod.mk.inj he).1
  · rintro ⟨U,V⟩ hu
    have he : U + V = L := mem_antidiagonal.mp hu
    have hs : U.support ⊆ L.support := by
      intro e he'
      simp only [Finsupp.mem_support_iff] at he' ⊢
      rw [← he,Finsupp.add_apply]
      omega
    have hU : latinMask U.support = U := by
      ext e
      specialize h e
      rw [← he,Finsupp.add_apply] at h
      simp only [latinMask_apply,Finsupp.mem_support_iff]
      split <;> omega
    have hV := latinMask_sum h hs
    rw [hU] at hV
    exact ⟨U.support,mem_powerset.mpr hs,Prod.ext hU (add_left_cancel (hV.trans he.symm))⟩
  · intro z _
    simp only [latinEdgeProd,latinMask_left,latinMask_right]

theorem latinEdgeShift {L : LatinBoard ι} (h : ∀ e, L e ≤ 1) (b : ι) :
    (∑ t ∈ antidiagonal L, latinEdgeProd 0 b t.1 t.2) =
      ∑ t ∈ antidiagonal L, latinEdgeProd 1 b t.1 t.2 := by
  rw [latinEdgeSum h, latinEdgeSum h]
  apply prod_congr rfl
  intro e _
  unfold latinRx latinRy
  ring

def latinSlice (K L C : LatinBoard ι) : Finset (LatinTriple ι) :=
  (latinAll ι).filter fun x => x.2.2 = C ∧ K ≤ x.1 ∧ L ≤ x.2.1

theorem latinSlice_le {K L C : LatinBoard ι} {x : LatinTriple ι}
    (hx : x ∈ latinSlice K L C) : K + L + C ≤ latinJ ι := by
  obtain ⟨h,rfl,hK,hL⟩ := mem_filter.mp hx
  rw [← (latinAll_mem _).mp h, ← add_assoc]
  exact add_le_add_left (add_le_add hK hL) _

theorem latinSlice_sum {K L C : LatinBoard ι} (hle : K + L + C ≤ latinJ ι)
    (s : ℤ) (b : ι) :
    (∑ x ∈ latinSlice K L C, latinEdgeProd s b (x.1 - K) (x.2.1 - L)) =
    ∑ t ∈ antidiagonal (latinJ ι - (K + L + C)), latinEdgeProd s b t.1 t.2 := by
  symm
  apply sum_bij (fun t _ => (t.1+K,t.2+L,C))
  · intro t ht
    refine mem_filter.mpr ⟨(latinAll_mem _).mpr ?_,rfl, le_add_left le_rfl,le_add_left le_rfl⟩
    dsimp only
    conv_rhs => rw [← tsub_add_cancel_of_le hle]
    exact (show t.1 + K + (t.2 + L + C) = t.1 + t.2 + (K + L + C) by ac_rfl).trans
      (congrArg (· + (K + L + C)) (mem_antidiagonal.mp ht))
  · intro u _ v _ he
    have h := Prod.mk.inj he
    exact Prod.ext (add_right_cancel h.1) (add_right_cancel (Prod.mk.inj h.2).1)
  · rintro ⟨A,B,C'⟩ hx
    obtain ⟨ht,hC,hK,hL⟩ := mem_filter.mp hx
    change C' = C at hC
    subst C'
    change K ≤ A at hK
    change L ≤ B at hL
    have hh : A + (B+C) = latinJ ι := (latinAll_mem _).mp ht
    refine ⟨(A-K,B-L),mem_antidiagonal.mpr ?_,?_⟩
    · apply add_right_cancel (b := K + L + C)
      rw [tsub_add_cancel_of_le hle]
      dsimp only
      calc
        _ = (A-K+K) + (B-L+L+C) := by ac_rfl
        _ = _ := by rw [tsub_add_cancel_of_le hK,tsub_add_cancel_of_le hL,hh]
    · simp [tsub_add_cancel_of_le hK,tsub_add_cancel_of_le hL]
  · intro t _
    simp only [add_tsub_cancel_right]

theorem latinSlice_swap (K L C : LatinBoard ι) (b : ι) :
    (∑ x ∈ latinSlice K L C, latinEdgeProd 0 b (x.1-K) (x.2.1-L)) =
    ∑ x ∈ latinSlice L K C, latinEdgeProd 1 b (x.1-L) (x.2.1-K) := by
  by_cases h : K + L + C ≤ latinJ ι
  · have h' : L + K + C ≤ latinJ ι := by rwa [add_comm L K]
    rw [latinSlice_sum h,latinSlice_sum h',add_comm L K]
    apply latinEdgeShift
    intro e
    rw [Finsupp.tsub_apply,latinJ_apply]
    omega
  · have h' : ¬ L + K + C ≤ latinJ ι := by rwa [add_comm L K]
    rw [sum_eq_zero (fun _ hx => (h (latinSlice_le hx)).elim),
      sum_eq_zero (fun _ hx => (h' (latinSlice_le hx)).elim)]

end GraphMatroidZenith

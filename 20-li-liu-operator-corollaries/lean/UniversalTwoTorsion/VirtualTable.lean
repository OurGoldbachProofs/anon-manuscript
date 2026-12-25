import UniversalTwoTorsion.VirtualSpaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace UniversalTwoTorsion.Virtual

theorem bit_lt {m i : ℕ} (hm : m ∈ lag) (hi : m.testBit i = true) : i < 64 := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
  exact ((valid_iff hr).2.2.2 i ((mask_bit _ _).mp hi)).1

theorem mask_unique {W : Submodule (ZMod 2) V} {m n : ℕ}
    (hm : m ∈ lag) (hn : n ∈ lag) (p : Represents m W) (q : Represents n W) : m = n := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  by_cases hi : i < 64
  · obtain ⟨v,rfl⟩ := enc_surj hi
    exact (p _).symm.trans (q _)
  · exact ⟨fun h => (hi (bit_lt hm h)).elim,fun h => (hi (bit_lt hn h)).elim⟩

theorem total : Nat.card {W : Submodule (ZMod 2) V // Lagrangian W} = 135 := by
  let f : ↥lag.toFinset → {W : Submodule (ZMod 2) V // Lagrangian W} :=
    fun m => ⟨(mask_space (List.mem_toFinset.mp m.2)).choose,
      (mask_space (List.mem_toFinset.mp m.2)).choose_spec.1.1⟩
  have spec (m : ↥lag.toFinset) : Represents m.val (f m).val :=
    (mask_space (List.mem_toFinset.mp m.2)).choose_spec.1.2
  have bij : Function.Bijective f := by
    constructor
    · intro m n e
      have h := spec m
      rw [e] at h
      exact Subtype.ext (mask_unique (List.mem_toFinset.mp m.2) (List.mem_toFinset.mp n.2)
        h (spec n))
    · intro W
      obtain ⟨m,hm,h⟩ := space_mask W.2
      let n : ↥lag.toFinset := ⟨m,List.mem_toFinset.mpr hm⟩
      exact ⟨n,Subtype.ext (Submodule.ext fun x => (spec n x).trans (h x).symm)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_eq_fintype_card,
    Fintype.card_coe, List.toFinset_card_of_nodup catalogue_size.2.1, catalogue_size.1]

/-- A nonzero common vector with a plane specified by its membership mask. -/
def Meets (W : Submodule (ZMod 2) V) (m : ℕ) : Prop :=
  ∃ v ∈ W, v ≠ 0 ∧ m.testBit (enc v) = true

theorem hits_iff {W : Submodule (ZMod 2) V} {m : ℕ} (hm : m ∈ lag) (p : Represents m W)
    (s : ℕ) : hits m s = true ↔ Meets W s := by
  simp only [hits, decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨i,hi,hb⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow
      (show m &&& s ≥ 2^1 from h)
    rw [Nat.testBit_and, Bool.and_eq_true] at hb
    obtain ⟨x,rfl⟩ := enc_surj (bit_lt hm hb.1)
    refine ⟨x,(p x).mpr hb.1,?_,hb.2⟩
    intro hx
    rw [hx,enc_zero] at hi
    omega
  · rintro ⟨x,hx,h0,hs⟩
    have hb : (m &&& s).testBit (enc x) = true := by
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨(p x).mp hx, hs⟩
    have hne : enc x ≠ 0 := fun e => h0 (enc_inj (e.trans enc_zero.symm))
    by_contra! h
    have hu : m &&& s < 2^(enc x) := lt_of_le_of_lt h (Nat.one_lt_two_pow hne)
    rw [Nat.testBit_lt_two_pow hu] at hb
    contradiction

theorem virtual_coordinates (v : V) :
    (A.testBit (enc v) = true ↔ v 0 = v 1 ∧ v 4 = 0 ∧ v 5 = 0) ∧
    (B.testBit (enc v) = true ↔ v 0 = v 1 ∧ v 2 = v 4 ∧ v 3 = v 5) ∧
    (C.testBit (enc v) = true ↔ v 0 = v 1 ∧ v 2 = 0 ∧ v 3 = 0) ∧
    (CJ.testBit (enc v) = true ↔ v 0 = v 1 ∧ v 2 = v 5 ∧ v 3 = v 4) := by
  have h : ∀ i : Fin 64,
      (A.testBit i = true ↔ i.val.testBit 0 = i.val.testBit 1 ∧ i.val.testBit 4 = false ∧
        i.val.testBit 5 = false) ∧
      (B.testBit i = true ↔ i.val.testBit 0 = i.val.testBit 1 ∧ i.val.testBit 2 = i.val.testBit 4 ∧
        i.val.testBit 3 = i.val.testBit 5) ∧
      (C.testBit i = true ↔ i.val.testBit 0 = i.val.testBit 1 ∧ i.val.testBit 2 = false ∧
        i.val.testBit 3 = false) ∧
      (CJ.testBit i = true ↔ i.val.testBit 0 = i.val.testBit 1 ∧ i.val.testBit 2 = i.val.testBit 5 ∧
        i.val.testBit 3 = i.val.testBit 4) := by decide +kernel
  have he : ∀ a b : ZMod 2, digit a = digit b ↔ a = b := by decide +kernel
  have hz : ∀ a : ZMod 2, digit a = false ↔ a = 0 := by decide +kernel
  have q := h ⟨enc v,enc_lt v⟩
  simpa only [enc, Nat.testBit_bit_succ, Nat.testBit_bit_zero, he, hz] using q

/-- The two tail representatives 6 and 7 stand for the two parities at t ≥ 6. -/
def Case (ν t u : ℕ) : Prop := ν ≤ 1 ∧ 1 ≤ t ∧ t ≤ 7 ∧ u ∈ odds

def options (ν t u : ℕ) : List ℕ :=
  if useC ν t u then [C,CJ] else [target ν t]

def imageMask (ν t u D : ℕ) : ℕ := spanMask (generators ν t u D)

def simultaneous (ν t u : ℕ) : List ℕ :=
  lag.filter (fun w => (actual ν t u).all (hits w))

theorem table_at {ν t u : ℕ} (h : Case ν t u) :
    (∀ m ∈ actual ν t u, m ∈ lag) ∧ (simultaneous ν t u).length = predicted ν t ∧
    (if useC ν t u then C ∈ actual ν t u ∧ CJ ∈ actual ν t u else
      ∀ w ∈ simultaneous ν t u, hits w (target ν t) = true) := by
  obtain ⟨hn,hl,hu,ho⟩ := h
  have hν : ν ∈ [0,1] := by simp; omega
  have ht : t ∈ [1,2,3,4,5,6,7] := by simp; omega
  have z := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp table.2 ν hν) t ht) u ho
  cases e : useC ν t u <;>
    simpa only [check, simultaneous, e, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      List.all_eq_true,List.contains_iff_mem,beq_iff_eq,and_assoc] using z

theorem actual_mem {ν t u D : ℕ} (h : Case ν t u) (hd : D ∈ odds) :
    imageMask ν t u D ∈ lag :=
  (table_at h).1 _ (List.mem_map.mpr ⟨D,hd,rfl⟩)

theorem option_mem {ν t u s : ℕ} (hs : s ∈ options ν t u) : s ∈ lag := by
  have h : s ∈ [A,B,C,CJ] := by
    simp only [options,target] at hs
    split_ifs at hs <;> simp at hs ⊢ <;> tauto
  exact List.contains_iff_mem.mp (List.all_eq_true.mp table.1 s h)

theorem case_C {ν t u : ℕ} (h : Case ν t u) (hc : useC ν t u = true) :
    (∃ D ∈ odds, imageMask ν t u D = C) ∧ (∃ D ∈ odds, imageMask ν t u D = CJ) := by
  simpa only [hc, ↓reduceIte, actual, List.mem_map, imageMask] using (table_at h).2.2

/-- In case C either virtual plane is realized. In A or B disjointness from
    the virtual space forces disjointness from at least one local image. -/
theorem virtual_selection {ν t u s : ℕ} (h : Case ν t u) (hs : s ∈ options ν t u)
    {W : Submodule (ZMod 2) V} (hW : Lagrangian W) (d : ¬ Meets W s) :
    ∃ D ∈ odds, ¬ Meets W (imageMask ν t u D) := by
  obtain ⟨w,hw,rep⟩ := space_mask hW
  have z := (table_at h).2.2
  by_contra! hall
  apply d
  by_cases hc : useC ν t u = true
  · simp only [options,hc,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hs
    have he : ∃ D ∈ odds, imageMask ν t u D = s := by
      rcases hs with rfl | rfl
      · exact (case_C h hc).1
      · exact (case_C h hc).2
    obtain ⟨D,hd,rfl⟩ := he
    exact hall _ hd
  · simp only [options,hc,Bool.false_eq_true,↓reduceIte,List.mem_singleton] at hs
    simp only [hc,Bool.false_eq_true,↓reduceIte] at z
    rw [hs,← hits_iff hw rep]
    apply z w
    refine List.mem_filter.mpr ⟨hw,List.all_eq_true.mpr ?_⟩
    intro m hm
    obtain ⟨D,hd,rfl⟩ := List.mem_map.mp hm
    exact (hits_iff hw rep _).mpr (hall _ hd)

#print axioms total
#print axioms hits_iff
#print axioms virtual_coordinates
#print axioms table_at
#print axioms actual_mem
#print axioms option_mem
#print axioms case_C
#print axioms virtual_selection

#print axioms bit_lt
#print axioms mask_unique

end UniversalTwoTorsion.Virtual

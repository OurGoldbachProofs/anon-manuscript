import AlgebraicLifting.Intersection.PickInterior

/-! # Exact closed and open lattice-point counts by columns -/

noncomputable section
namespace AlgebraicLifting.Intersection.Pick
open MeasureTheory Set

variable {V : Finset (ℤ × ℤ)} {P : Set (ℝ × ℝ)} {a b x y : ℝ}

def lattice (P : Set (ℝ × ℝ)) := embed ⁻¹' P

def count (P : Set (ℝ × ℝ)) : ℕ := (lattice P).ncard

def inside (P : Set (ℝ × ℝ)) : ℕ := count (interior P)

def boundary (P : Set (ℝ × ℝ)) : ℕ := count (frontier P)

def columns (S : Finset ℤ) (T : ℤ → Finset ℤ) : Finset (ℤ × ℤ) :=
  S.biUnion fun i => (T i).image (Prod.mk i)

theorem mem_columns {S : Finset ℤ} {T : ℤ → Finset ℤ} {i j : ℤ} :
    (i,j) ∈ columns S T ↔ i ∈ S ∧ j ∈ T i := by
  simp [columns]

theorem card_columns (S : Finset ℤ) (T : ℤ → Finset ℤ) :
    (columns S T).card = ∑ i ∈ S, (T i).card := by
  unfold columns
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun i _ => Finset.card_image_of_injective _ ?_)
    exact fun _ _ h => congrArg Prod.snd h
  intro i _ j _ h
  apply Finset.disjoint_left.mpr
  intro p hp hp'
  obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨_,_,he⟩ := Finset.mem_image.mp hp'
  exact h (congrArg Prod.fst he.symm)

theorem lattice_columns {l r : ℤ} (hk : IsCompact P) (hc : Convex ℝ P)
    (hp : Prod.fst '' P = Icc (l : ℝ) r) :
    lattice P = (columns (Finset.Icc l r) (fun i =>
      Finset.Icc ⌈-upper (mirror '' P) i⌉ ⌊upper P i⌋) : Set _) := by
  ext ⟨i,j⟩
  change ((i : ℝ),(j : ℝ)) ∈ P ↔ (i,j) ∈ columns _ _
  rw [mem_columns, Finset.mem_Icc, Finset.mem_Icc, Int.ceil_le, Int.le_floor]
  constructor
  · intro h
    have hh : (i : ℝ) ∈ Icc (l : ℝ) r := hp.le ⟨_,h,rfl⟩
    exact ⟨⟨Int.cast_le.mp hh.1,Int.cast_le.mp hh.2⟩, lower_le hk h, le_upper hk h⟩
  · rintro ⟨⟨h₁,h₂⟩,h⟩
    exact (fiber_eq hk hc (hp.ge ⟨Int.cast_le.mpr h₁,Int.cast_le.mpr h₂⟩)).ge h

theorem interior_columns {l r : ℤ} (hk : IsCompact P) (hc : Convex ℝ P)
    (hn : (interior P).Nonempty) (hp : Prod.fst '' P = Icc (l : ℝ) r) :
    lattice (interior P) = (columns (Finset.Ioo l r) (fun i =>
      Finset.Ioo ⌊-upper (mirror '' P) i⌋ ⌈upper P i⌉) : Set _) := by
  ext ⟨i,j⟩
  change ((i : ℝ),(j : ℝ)) ∈ interior P ↔ (i,j) ∈ columns _ _
  rw [mem_columns, Finset.mem_Ioo, Finset.mem_Ioo, Int.floor_lt, Int.lt_ceil]
  constructor
  · intro h
    have hh := proj_interior hp h
    exact ⟨⟨Int.cast_lt.mp hh.1,Int.cast_lt.mp hh.2⟩,(interior_fiber hk hc hn hp hh).le h⟩
  · rintro ⟨⟨h₁,h₂⟩,h⟩
    exact (interior_fiber hk hc hn hp ⟨Int.cast_lt.mpr h₁,Int.cast_lt.mpr h₂⟩).ge h

theorem card_closed (h : -x ≤ y) :
    ((Finset.Icc ⌈-x⌉ ⌊y⌋).card : ℝ) = (⌊x⌋ : ℝ) + (⌊y⌋ : ℝ) + 1 := by
  have hh : ⌈-x⌉ ≤ ⌊y⌋ + 1 :=
    Int.ceil_le.mpr (by push_cast; exact h.trans (Int.lt_floor_add_one y).le)
  rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.ceil_neg]
  push_cast
  ring

theorem card_open (h : -x < y) :
    ((Finset.Ioo ⌊-x⌋ ⌈y⌉).card : ℝ) = (⌈x⌉ : ℝ) + (⌈y⌉ : ℝ) - 1 := by
  have hh : ⌊-x⌋ < ⌈y⌉ := Int.lt_ceil.mpr ((Int.floor_le _).trans_lt h)
  rw [Int.card_Ioo, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.floor_neg]
  push_cast
  ring

theorem count_closed {l r : ℤ} (hk : IsCompact P) (hc : Convex ℝ P)
    (hp : Prod.fst '' P = Icc (l : ℝ) r) :
    (count P : ℝ) = ∑ i ∈ Finset.Icc l r,
      ((⌊upper (mirror '' P) i⌋ : ℝ) + ⌊upper P i⌋ + 1) := by
  rw [count, lattice_columns hk hc hp, ncard_coe_finset, card_columns, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun i hi => card_closed ?_)
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hi
  exact le_upper hk (lower_mem hk (hp.ge ⟨Int.cast_le.mpr h₁,Int.cast_le.mpr h₂⟩))

theorem count_open {l r : ℤ} (hk : IsCompact P) (hc : Convex ℝ P)
    (hn : (interior P).Nonempty) (hp : Prod.fst '' P = Icc (l : ℝ) r) :
    (inside P : ℝ) = ∑ i ∈ Finset.Ioo l r,
      ((⌈upper (mirror '' P) i⌉ : ℝ) + ⌈upper P i⌉ - 1) := by
  rw [inside, count, interior_columns hk hc hn hp, ncard_coe_finset, card_columns, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun i hi => card_open ?_)
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ioo.mp hi
  exact width_pos hk hc hn hp ⟨Int.cast_lt.mpr h₁,Int.cast_lt.mpr h₂⟩

theorem count_decompose (hk : IsCompact P) (hf : (lattice P).Finite) :
    count P = inside P + boundary P := by
  have e : lattice P = lattice (interior P) ∪ lattice (frontier P) := by
    rw [frontier, hk.isClosed.closure_eq, lattice, lattice, lattice, ← preimage_union,
      union_sdiff_cancel interior_subset]
  have hd : Disjoint (lattice (interior P)) (lattice (frontier P)) :=
    disjoint_left.mpr (fun _ h h' => h'.2 h)
  rw [e] at hf
  exact (congrArg Set.ncard e).trans (ncard_union_eq hd (hf.subset subset_union_left)
    (hf.subset subset_union_right))

end AlgebraicLifting.Intersection.Pick

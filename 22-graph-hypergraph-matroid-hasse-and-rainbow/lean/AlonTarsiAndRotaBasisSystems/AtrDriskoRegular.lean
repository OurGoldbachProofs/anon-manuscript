import AlonTarsiAndRotaBasisSystems.AtrGlynn

/-!
# Finite differences on prescribed supports

For a regular bipartite board of degree `m`, the alternating sum of its
ordered factorizations can be computed by Boolean row masks. Only edges
of the board are differentiated. Other entries are fixed at one, allowing
the masks to be combined with extra factors of a full determinant.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Atr.Drisko

noncomputable section

variable {n m : ℕ} {R : Type*} [CommRing R]

/-- The complement of the row support is frozen at one. -/
def row (R : Type*) [CommRing R] (t : Finset (Fin n)) (s : Fin n → Bool) : R :=
  ∏ j, if s j then 1 else if j ∈ t then -1 else 0

def Covers (t : Finset (Fin n)) (f : Fin m → Fin n) : Prop :=
  ∀ j ∈ t, ∃ i, f i = j

/-- The Boolean row sum tests whether the word hits every required letter. -/
theorem row_word (t : Finset (Fin n)) (f : Fin m → Fin n) [Decidable (Covers t f)] :
    (∑ s : Fin n → Bool, row R t s * ∏ i, Atr.Glynn.bit R (s (f i))) =
      if Covers t f then (1 : R) else 0 := by
  have hf (s : Fin n → Bool) :
      (∏ i, Atr.Glynn.bit R (s (f i))) =
      ∏ j, ∏ _i ∈ Finset.univ.filter (fun i => f i = j), Atr.Glynn.bit R (s j) := by
    rw [← Finset.prod_fiberwise Finset.univ f (fun i => Atr.Glynn.bit R (s (f i)))]
    refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]
  let W (j : Fin n) (b : Bool) : R :=
    (if b then 1 else if j ∈ t then -1 else 0) *
      ∏ _i ∈ Finset.univ.filter (fun i => f i = j), Atr.Glynn.bit R b
  simp_rw [hf, row, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ => Bool) W]
  by_cases h : Covers t f
  · rw [ite_eq_left h]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [Fintype.sum_bool]
    by_cases hj : j ∈ t
    · obtain ⟨i, hi⟩ := h j hj
      have hz : (∏ _k ∈ Finset.univ.filter (fun k => f k = j), Atr.Glynn.bit R false) = 0 :=
        Finset.prod_eq_zero (i := i) (by simp [hi]) rfl
      simp only [W, hz]
      simp [Atr.Glynn.bit]
    · simp [W, hj, Atr.Glynn.bit]
  · rw [ite_eq_right h]
    obtain ⟨j, hj⟩ := not_forall.mp h
    obtain ⟨ht, hm⟩ := Classical.not_imp.mp hj
    have hem : Finset.univ.filter (fun k => f k = j) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr (fun k hk => hm ⟨k, (Finset.mem_filter.mp hk).2⟩)
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [Fintype.sum_bool]
    simp [W, hem, ht]

/-- Hitting the whole support forces at least as many slots as letters. -/
theorem Covers.card_le {t : Finset (Fin n)} {f : Fin m → Fin n} (h : Covers t f) :
    t.card ≤ m := by
  have hs : t ⊆ Finset.univ.image f := fun j hj => by
    obtain ⟨i, hi⟩ := h j hj
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans (by simp))

/-- Tight covers are exactly enumerations of the support without repetitions. -/
theorem Covers.equiv {t : Finset (Fin n)} {f : Fin m → Fin n}
    (h : Covers t f) (ht : t.card = m) :
    ∃ e : Fin m ≃ ↥t, (fun i => (e i).val) = f := by
  choose g hg using fun j : ↥t => h j j.property
  have hi : Function.Injective g := fun a b hab =>
    Subtype.ext ((hg a).symm.trans ((congrArg f hab).trans (hg b)))
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hi, by simp [ht]⟩)
  refine ⟨e.symm, funext fun i => ?_⟩
  have he : g (e.symm i) = i := e.apply_symm_apply i
  exact (hg _).symm.trans (congrArg f he)

/-- A row supported on `m` slots has the same polarization factor as a full row. -/
theorem row_power (t : Finset (Fin n)) (ht : t.card = m) (y : Fin n → R) :
    (∑ s : Fin n → Bool, row R t s * (∑ j, Atr.Glynn.bit R (s j) * y j) ^ m) =
      m.factorial * ∏ j ∈ t, y j := by
  classical
  simp_rw [Fintype.sum_pow, Finset.mul_sum, Finset.prod_mul_distrib, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, row_word]
  have hc : (m.factorial : R) * ∏ j ∈ t, y j = ∑ _e : Fin m ≃ ↥t, ∏ j ∈ t, y j := by
    let e : Fin m ≃ ↥t := Fintype.equivOfCardEq (by simp [ht])
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_equiv e, Fintype.card_fin, nsmul_eq_mul]
  rw [hc]
  symm
  refine Fintype.sum_of_injective (fun e : Fin m ≃ ↥t => fun i => (e i).val)
    (fun _ _ h => Equiv.ext (fun i => Subtype.ext (congrFun h i))) _ _ ?_ ?_
  · intro f hf
    have hn : ¬Covers t f := fun h => hf (h.equiv ht)
    rw [ite_eq_right hn, zero_mul]
  · intro e
    have he : Covers t (fun i => (e i).val) := fun j hj =>
      ⟨e.symm ⟨j, hj⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
    rw [ite_eq_left he, one_mul, ← t.prod_coe_sort y]
    exact (e.prod_comp (fun x => y x.val)).symm

/-- The signed sum over ordered permutation covers of the row supports. -/
def coversSum (m : ℕ) (T : Fin n → Finset (Fin n)) : ℤ := by
  classical
  exact ∑ σ : Fin m → Equiv.Perm (Fin n),
    if ∀ i, Covers (T i) (fun j => σ j i) then
      ∏ j, (Equiv.Perm.sign (σ j) : ℤ) else 0

theorem coversSum_zero (T : Fin n → Finset (Fin n)) (i : Fin n) (hi : m < (T i).card) :
    coversSum m T = 0 := by
  refine Finset.sum_eq_zero fun σ _ => ?_
  exact ite_eq_right (fun h => hi.not_ge ((h i).card_le))

/-- Boolean evaluation of the ordered cover sum. -/
theorem coversSum_cast (m : ℕ) (T : Fin n → Finset (Fin n)) :
    (coversSum m T : R) =
      ∑ b : Fin n → Fin n → Bool,
        (∏ i, row R (T i) (b i)) * (Atr.Glynn.board R b).det ^ m := by
  classical
  have hdet (b : Fin n → Fin n → Bool) :
      (Atr.Glynn.board R b).det ^ m = ∑ σ : Fin m → Equiv.Perm (Fin n),
        (∏ j, ((Equiv.Perm.sign (σ j) : ℤ) : R)) *
        ∏ i, ∏ j, Atr.Glynn.bit R (b i (σ j i)) := by
    rw [← Matrix.det_transpose, Matrix.det_apply', Fintype.sum_pow]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_comm (f := fun (j : Fin m) i =>
      (Atr.Glynn.board R b).transpose (σ j i) i)]
    rfl
  simp_rw [hdet, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold coversSum
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp_rw [mul_left_comm _ (∏ j, ((Equiv.Perm.sign (σ j) : ℤ) : R))]
  rw [← Finset.mul_sum]
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ => Fin n → Bool)
    (fun i s => row R (T i) s * ∏ j, Atr.Glynn.bit R (s (σ j i)))]
  simp_rw [row_word, Fintype.prod_ite_zero]
  split <;> simp

/-- Count the degree seen from a column. -/
def col (T : Fin n → Finset (Fin n)) (j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => j ∈ T i)

theorem degree_product (T : Fin n → Finset (Fin n)) (hc : ∀ j, (col T j).card = m)
    (y : Fin n → R) : (∏ i, ∏ j ∈ T i, y j) = ∏ j, y j ^ m := by
  have he (i : Fin n) : (∏ j ∈ T i, y j) = ∏ j, if j ∈ T i then y j else 1 := by
    rw [← Finset.prod_filter]
    simp
  simp_rw [he]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Finset.prod_filter, Finset.prod_const]
  exact congrArg (fun k : ℕ => y j ^ k) (hc j)

theorem board_moment (T : Fin n → Finset (Fin n)) (hr : ∀ i, (T i).card = m)
    (hc : ∀ j, (col T j).card = m) (y : Fin n → R) :
    (∑ b : Fin n → Fin n → Bool, (∏ i, row R (T i) (b i)) *
      ∏ i, ((Atr.Glynn.board R b).mulVec y i) ^ m) =
      (m.factorial : R) ^ n * ∏ j, y j ^ m := by
  simp_rw [← Finset.prod_mul_distrib]
  change (∑ b : Fin n → Fin n → Bool,
    ∏ i, row R (T i) (b i) * (∑ j, Atr.Glynn.bit R (b i j) * y j) ^ m) = _
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Fin n → Bool)
    (fun i s => row R (T i) s * (∑ j, Atr.Glynn.bit R (s j) * y j) ^ m)]
  simp_rw [fun i => row_power (T i) (hr i) y]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    degree_product T hc]

/-- Glynn's regular-board identity including the extension-field case. -/
theorem regular_residue {K : Type*} [Field K] [Fintype K] (h : m + 1 = Fintype.card K)
    (T : Fin n → Finset (Fin n)) (hr : ∀ i, (T i).card = m)
    (hc : ∀ j, (col T j).card = m) :
    (coversSum m T : K) = (m.factorial : K) ^ n := by
  have he : Fintype.card K - 1 = m := by rw [← h, Nat.add_sub_cancel]
  have hv : (∑ y : Fin n → K, ∏ i, y i ^ m) = (-1 : K) ^ n := by
    rw [← Fintype.prod_sum (κ := fun _ : Fin n => K) (fun _ x => x ^ m)]
    have hu : (∑ x : K, x ^ m) = -1 := he ▸ Atr.Glynn.top_sum K
    simp_rw [hu]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hb (b : Fin n → Fin n → Bool) :
      (Atr.Glynn.board K b).det ^ m * (-1 : K) ^ n =
        ∑ y, ∏ i, ((Atr.Glynn.board K b).mulVec y i) ^ m := by
    have H := Atr.Glynn.pullback (Atr.Glynn.board K b) (fun y => ∏ i, y i ^ m)
    rw [he, hv] at H
    exact H.symm
  apply mul_right_cancel₀ (pow_ne_zero n (neg_ne_zero.mpr (one_ne_zero (α := K))))
  rw [coversSum_cast, Finset.sum_mul]
  simp_rw [mul_assoc, hb, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [board_moment T hr hc]
  rw [← Finset.mul_sum, hv]

theorem regular_nonzero {p : ℕ} (hp : Nat.Prime p) (h : m + 1 = p)
    (T : Fin n → Finset (Fin n)) (hr : ∀ i, (T i).card = m)
    (hc : ∀ j, (col T j).card = m) :
    coversSum m T ≠ 0 := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  have hm : m < p := h ▸ Nat.lt_succ_self m
  have hf : (m.factorial : ZMod p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p, hp.dvd_factorial]
    exact Nat.not_le.mpr hm
  intro hz
  have he := regular_residue (h.trans (ZMod.card p).symm) T hr hc
  rw [hz, Int.cast_zero] at he
  exact pow_ne_zero n hf he.symm

end

end Atr.Drisko

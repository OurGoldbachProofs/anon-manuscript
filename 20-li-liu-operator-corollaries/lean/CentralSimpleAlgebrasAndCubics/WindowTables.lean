import CentralSimpleAlgebrasAndCubics.Interfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace CentralSimpleAlgebrasAndCubics
namespace Window


variable {m k : ℕ} [NeZero m]

/-- The exact embedding c ↦ c/m in the rational circle. -/
def fraction (m : ℕ) [NeZero m] : ZMod m →+ AddCircle (1 : ℚ) :=
  ZMod.lift m ⟨AddMonoidHom.mk' (fun j => ↑(j / m : ℚ)) (by simp [add_div]),
    by simp⟩

theorem fraction_val (c : ZMod m) : fraction m c = ↑(c.val / m : ℚ) := by
  have h (j : ℤ) : fraction m (j : ZMod m) = ↑(j / m : ℚ) := by simp [fraction]
  simpa using h c.val

theorem fraction_injective (m : ℕ) [NeZero m] : Function.Injective (fraction m) := by
  intro x y hxy
  have h : (0 : ℚ) < m := Nat.cast_pos.mpr (NeZero.pos _)
  rwa [fraction_val, fraction_val, AddCircle.coe_eq_coe_iff_of_mem_Ico,
    div_left_inj₀ h.ne', Nat.cast_inj, (ZMod.val_injective m).eq_iff] at hxy <;>
    exact ⟨by positivity, by simpa only [zero_add, div_lt_one h, Nat.cast_lt] using ZMod.val_lt _⟩

def table (q : Fin k ↪ ℕ) (c : Fin k → ZMod m) : Local :=
  ∑ i, Finsupp.single (q i) (fraction m (c i))

theorem table_at (q : Fin k ↪ ℕ) (c : Fin k → ZMod m) (i : Fin k) :
    table q c (q i) = fraction m (c i) := by
  simp [table, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply, q.injective.eq_iff]

theorem table_outside (q : Fin k ↪ ℕ) (c : Fin k → ZMod m) (v : ℕ)
    (hv : ∀ i, q i ≠ v) : table q c v = 0 := by
  simp [table, Finsupp.coe_finsetSum, Finset.sum_apply, hv]

theorem total_table (q : Fin k ↪ ℕ) (c : Fin k → ZMod m) :
    total (table q c) = fraction m (∑ i, c i) := by
  unfold total table
  rw [← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl), map_sum]
  exact Finset.sum_congr rfl fun _ _ => Finsupp.sum_single_index rfl

theorem total_zero_iff (q : Fin k ↪ ℕ) (c : Fin k → ZMod m) :
    total (table q c) = 0 ↔ ∑ i, c i = 0 := by
  rw [total_table, map_eq_zero_iff _ (fraction_injective m)]

def denominator (c : Fin k → ZMod m) : ℕ := Finset.univ.lcm fun i => addOrderOf (c i)

theorem denominator_dvd {m : ℕ} (c : Fin k → ZMod m) (n : ℕ) :
    denominator c ∣ n ↔ ∀ i, n • c i = 0 := by
  simp [denominator, Finset.lcm_dvd_iff, addOrderOf_dvd_iff_nsmul_eq_zero]

theorem denominator_bound {m : ℕ} (c : Fin k → ZMod m) : denominator c ∣ m := by
  rw [denominator_dvd]
  intro i
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem denominator_pos (c : Fin k → ZMod m) : 0 < denominator c :=
  Nat.pos_of_dvd_of_pos (denominator_bound c) (NeZero.pos _)

theorem table_killed (q : Fin k ↪ ℕ) (c : Fin k → ZMod m) (n : ℕ) :
    n • table q c = 0 ↔ denominator c ∣ n := by
  rw [denominator_dvd]
  constructor
  · intro h i
    have H := DFunLike.congr_fun h (q i)
    rw [Finsupp.nsmul_apply, table_at, ← map_nsmul] at H
    exact (map_eq_zero_iff _ (fraction_injective m)).mp H
  · intro h
    ext p
    by_cases hp : ∃ i, q i = p
    · obtain ⟨i, rfl⟩ := hp
      rw [Finsupp.nsmul_apply, table_at, ← map_nsmul, h, map_zero, Finsupp.zero_apply]
    · push Not at hp
      rw [Finsupp.nsmul_apply, table_outside q c p hp, smul_zero, Finsupp.zero_apply]

theorem order_table (q : Fin k ↪ ℕ) (c : Fin k → ZMod m) :
    addOrderOf (table q c) = denominator c :=
  Nat.dvd_antisymm (addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    ((table_killed q c _).mpr dvd_rfl))
    ((table_killed q c _).mp (addOrderOf_nsmul_eq_zero _))

theorem table_exists {inv : Invariants} (h : Existence inv)
    (q : Fin k ↪ ℕ) (hq : ∀ i, (q i).Prime) (c : Fin k → ZMod m) (hc : ∑ i, c i = 0) :
    ∃ A : CSA.{0,0} ℚ, inv (br A) = table q c := by
  obtain ⟨a,ha⟩ := h (table q c) (by
    intro p _ hnp
    exact table_outside _ _ _ fun i hi => hnp (hi ▸ hq i)) (by
    rw [table_outside _ _ _ (fun i => (hq i).ne_zero), smul_zero])
    ((total_zero_iff q c).mpr hc)
  obtain ⟨A,rfl⟩ := Quotient.exists_rep a
  exact ⟨A,ha⟩

theorem singleton_value (v : Local) (p : ℕ) (h : ∀ q, q ≠ p → v q = 0) :
    total v = v p := by
  have hv : v = Finsupp.single p (v p) := by
    ext q
    by_cases hp : q = p
    · simp [hp]
    · simp [h q hp, Ne.symm hp]
  unfold total
  conv => lhs; rw [hv]
  exact Finsupp.sum_single_index rfl

theorem single_place_impossible {inv : Invariants} (h : Reciprocity inv) (p : ℕ) :
    ¬∃ c, inv c p ≠ 0 ∧ ∀ q, q ≠ p → inv c q = 0 := by
  rintro ⟨c,hp,hq⟩
  exact hp ((singleton_value _ _ hq).symm.trans (h c))

end Window
end CentralSimpleAlgebrasAndCubics
end

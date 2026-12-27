import CentralSimpleAlgebrasAndCubics.WindowABHN

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace CentralSimpleAlgebrasAndCubics
namespace Window


variable {inv : Invariants} {D B : CSA.{0,0} ℚ}
variable {E : Type} [Field E] [Algebra ℚ E]

theorem reduction_divisors (comp : Comparison inv) (idx : GlobalIndex inv)
    (red : IndexReduction B E) (sb : SBField B E) (D : CSA.{0,0} ℚ) :
    ∃ d : ℕ, ExtendedIndex D E d ∧ ∀ n, n ∣ d ↔
      ∀ r : ℕ, n ∣ addOrderOf (inv (br D) + r • inv (br B)) := by
  refine red sb D (twists D B) (fun r => addOrderOf (inv (br D) + r • inv (br B))) rfl
    (twists_step D B) ?_
  intro r
  rw [← twist_invariants comp]
  exact index_order idx _

theorem periodic (v : Local) {m : ℕ} (h : m • v = 0) (r : ℕ) :
    (r % m) • v = r • v := by
  calc
    _ = (r % m + m * (r/m)) • v := by
      rw [add_smul, mul_comm m, mul_smul, h, smul_zero, add_zero]
    _ = _ := by rw [Nat.mod_add_div]

def reduced (m : ℕ) (u v : Local) : ℕ :=
  (Finset.range m).gcd (fun r => addOrderOf (u + r • v))

/-- Finite gcd of true division indices over the ground field. -/
theorem reduction (comp : Comparison inv) (idx : GlobalIndex inv)
    (red : IndexReduction B E) (sb : SBField B E) (D : CSA.{0,0} ℚ)
    {m : ℕ} (hm : 0 < m) (hb : m • inv (br B) = 0) :
    ExtendedIndex D E (reduced m (inv (br D)) (inv (br B))) ∧
    ∀ r : ℕ, HasIndex (br (twists D B r)) (addOrderOf (inv (br D) + r • inv (br B))) := by
  obtain ⟨d,hd,h⟩ := reduction_divisors comp idx red sb D
  have he : d = reduced m (inv (br D)) (inv (br B)) := by
    apply Nat.dvd_antisymm
    · exact Finset.dvd_gcd fun r _ => (h d).mp dvd_rfl r
    · apply (h _).mpr
      intro r
      rw [← periodic _ hb r]
      exact Finset.gcd_dvd (Finset.mem_range.mpr (Nat.mod_lt _ hm))
  exact ⟨he ▸ hd, fun r => by rw [← twist_invariants comp]; exact index_order idx _⟩

theorem index_drop (comp : Comparison inv) (idx : GlobalIndex inv)
    (red : IndexReduction D E) (sb : SBField D E) {m : ℕ} (hm : 0 < m)
    (hD : m • inv (br D) = 0) : ExtendedIndex D E 1 := by
  obtain ⟨d,hd,h⟩ := reduction_divisors comp idx red sb D
  have h₁ := (h d).mp dvd_rfl (m - 1)
  rw [← succ_nsmul', Nat.sub_add_cancel hm, hD, addOrderOf_zero] at h₁
  rwa [Nat.eq_one_of_dvd_one h₁] at hd

theorem index_preserved (comp : Comparison inv) (idx : GlobalIndex inv)
    (red : IndexReduction B E) (sb : SBField B E) {m : ℕ}
    (hD : m • inv (br D) = 0) (p : ℕ) (hp : addOrderOf (inv (br D) p) = m)
    (hb : inv (br B) p = 0) : ExtendedIndex D E m := by
  obtain ⟨d,hd,h⟩ := reduction_divisors comp idx red sb D
  have h₁ := (h d).mp dvd_rfl 0
  rw [zero_smul, add_zero] at h₁
  have h₂ : m ∣ d := by
    apply (h m).mpr
    intro r
    have hr := DFunLike.congr_fun (addOrderOf_nsmul_eq_zero (inv (br D) + r • inv (br B))) p
    rw [Finsupp.nsmul_apply, Finsupp.add_apply, Finsupp.nsmul_apply, hb, smul_zero, add_zero,
      Finsupp.zero_apply] at hr
    exact hp ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr hr
  have he := Nat.dvd_antisymm (h₁.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hD)) h₂
  exact he ▸ hd

variable {m k : ℕ} [NeZero m]

theorem coordinate_order (q : Fin k ↪ ℕ) (c : Fin k → ZMod m) (i : Fin k) (hi : c i = 1) :
    addOrderOf (table q c (q i)) = m := by
  rw [table_at, hi]
  have h (n : ℕ) : addOrderOf (fraction m 1) ∣ n ↔ m ∣ n := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← map_nsmul, map_eq_zero_iff _ (fraction_injective m),
      ← addOrderOf_dvd_iff_nsmul_eq_zero, ZMod.addOrderOf_one]
  exact Nat.dvd_antisymm ((h _).mpr dvd_rfl) ((h _).mp dvd_rfl)

theorem full_denominator {m : ℕ} (c : Fin k → ZMod m) (i : Fin k) (hi : c i = 1) :
    denominator c = m := by
  have h := (denominator_dvd c _).mp (dvd_refl _) i
  rw [hi, ← addOrderOf_dvd_iff_nsmul_eq_zero, ZMod.addOrderOf_one] at h
  exact Nat.dvd_antisymm (denominator_bound c) h

/-- Two explicit prescriptions on the same four primes exhibit opposite changes in index. -/
theorem paired (comp : Comparison inv) (idx : GlobalIndex inv) (exist : Existence inv)
    (q : Fin 4 ↪ ℕ) (hq : ∀ i, (q i).Prime) (m : ℕ) [NeZero m] :
    ∃ D B : CSA.{0,0} ℚ, inv (br D) = table q ![(1 : ZMod m),-1,0,0] ∧
      inv (br B) = table q ![(0 : ZMod m),0,1,-1] ∧
      HasPeriod D m ∧ HasIndex (br D) m ∧ HasPeriod B m ∧ HasIndex (br B) m ∧
      (∀ (K : Type) [Field K] [Algebra ℚ K], IndexReduction D K → SBField D K →
        ExtendedIndex D K 1) ∧
      (∀ (K : Type) [Field K] [Algebra ℚ K], IndexReduction B K → SBField B K →
        ExtendedIndex D K m) := by
  let c := ![(1 : ZMod m),-1,0,0]
  let e := ![(0 : ZMod m),0,1,-1]
  obtain ⟨D,hD⟩ := table_exists exist q hq c (by simp [c, Fin.sum_univ_succ])
  obtain ⟨B,hB⟩ := table_exists exist q hq e (by simp [e, Fin.sum_univ_succ])
  have hd := period_index comp idx hD
  have hb := period_index comp idx hB
  rw [full_denominator c 0 rfl] at hd
  rw [full_denominator e 2 rfl] at hb
  have hm : m • inv (br D) = 0 := by
    rw [hD, table_killed]
    exact denominator_bound c
  refine ⟨D,B,hD,hB,hd.1,hd.2,hb.1,hb.2,?_,?_⟩
  · intro K _ _ red sb
    exact index_drop comp idx red sb (NeZero.pos _) hm
  · intro K _ _ red sb
    apply index_preserved comp idx red sb hm (q 0)
    · rw [hD]
      exact coordinate_order q c 0 rfl
    · rw [hB, table_at, show e 0 = 0 from rfl, map_zero]

end Window
end CentralSimpleAlgebrasAndCubics
end

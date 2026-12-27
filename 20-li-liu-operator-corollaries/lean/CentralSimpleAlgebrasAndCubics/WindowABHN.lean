import CentralSimpleAlgebrasAndCubics.WindowPrimes
import CentralSimpleAlgebrasAndCubics.WindowTables
import CentralSimpleAlgebrasAndCubics.CentralProduct

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace CentralSimpleAlgebrasAndCubics
namespace Window


def tensor {F : Type} [Field F] (A B : CSA.{0,0} F) : CSA.{0,0} F := by
  letI := Central.simpleTensor F A B
  letI := Central.tensorCentral F A B
  exact Central.pack F (TensorProduct F A B)

/-- Start with D, then tensor on the right with r copies of B. -/
def twists {F : Type} [Field F] (D B : CSA.{0,0} F) : ℕ → CSA.{0,0} F
  | 0 => D
  | r+1 => tensor (twists D B r) B

theorem twists_step {F : Type} [Field F] (D B : CSA.{0,0} F) (r : ℕ) :
    Nonempty (twists D B (r+1) ≃ₐ[F] TensorProduct F (twists D B r) B) :=
  ⟨AlgEquiv.refl⟩

/-- Positive generator of the exponents whose tensor powers are Brauer-equivalent to the field. -/
def HasPeriod {F : Type} [Field F] (A : CSA.{0,0} F) (d : ℕ) : Prop :=
  0 < d ∧ ∀ n, br (twists (ground F) A n) = br (ground F) ↔ d ∣ n

variable {inv : Invariants}

theorem twist_invariants (comp : Comparison inv) (D B : CSA.{0,0} ℚ) (r : ℕ) :
    inv (br (twists D B r)) = inv (br D) + r • inv (br B) := by
  induction r with
  | zero => rw [twists, zero_smul, add_zero]
  | succ r ih =>
    rw [comp.1 _ _ _ (twists_step D B r), ih, add_assoc, succ_nsmul]

theorem power_splits (comp : Comparison inv) (A : CSA.{0,0} ℚ) (n : ℕ) :
    br (twists (ground ℚ) A n) = br (ground ℚ) ↔ n • inv (br A) = 0 := by
  rw [← comp.2, twist_invariants comp, (comp.2 _).mpr rfl, zero_add]

theorem index_order (idx : GlobalIndex inv) (c : BrauerGroup.{0,0} ℚ) :
    HasIndex c (addOrderOf (inv c)) := by
  obtain ⟨d,hd,hdvd⟩ := idx c
  have he : d = addOrderOf (inv c) := Nat.dvd_antisymm
    ((hdvd _).mpr (addOrderOf_nsmul_eq_zero _))
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ((hdvd _).mp dvd_rfl))
  exact he ▸ hd

variable {k m X H : ℕ}

theorem period_index [NeZero m] (comp : Comparison inv) (idx : GlobalIndex inv)
    {A : CSA.{0,0} ℚ} {q : Fin k ↪ ℕ} {c : Fin k → ZMod m}
    (h : inv (br A) = table q c) :
    HasPeriod A (denominator c) ∧ HasIndex (br A) (denominator c) := by
  constructor
  · refine ⟨denominator_pos c, fun n => ?_⟩
    rw [power_splits comp, h, table_killed]
  · have hi := index_order idx (br A)
    rwa [h, order_table] at hi

theorem prescription (comp : Comparison inv) (exist : Existence inv) (idx : GlobalIndex inv)
    (hm : 2 ≤ m) (room : Room k (Nat.totient m) (2*m) X H) (erh : ProgressionERH m X H)
    (c : Fin k → ZMod m) (hc : ∑ i, c i = 0) :
    ∃ (q : Fin k ↪ ℕ) (A : CSA.{0,0} ℚ),
      (∀ i, X < q i ∧ q i ≤ X+H ∧ (q i).Prime ∧ q i % m = 1) ∧
      (∀ i, inv (br A) (q i) = ↑((c i).val / m : ℚ)) ∧
      (∀ p, (∀ i, q i ≠ p) → inv (br A) p = 0) ∧
      HasPeriod A (denominator c) ∧ HasIndex (br A) (denominator c) := by
  let : NeZero m := ⟨by omega⟩
  obtain ⟨q,hq⟩ := select_progression hm room erh
  obtain ⟨A,hA⟩ := table_exists exist q (fun i => (hq i).2.2.1) c hc
  refine ⟨q,A,hq,fun i => ?_,fun p hp => ?_,period_index comp idx hA⟩
  · rw [hA, table_at, fraction_val]
  · rw [hA, table_outside _ _ _ hp]

end Window
end CentralSimpleAlgebrasAndCubics
end

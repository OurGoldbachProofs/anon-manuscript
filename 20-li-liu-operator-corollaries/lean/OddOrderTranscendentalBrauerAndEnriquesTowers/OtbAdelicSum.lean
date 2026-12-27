import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbArtinCharacter
import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbExactIndex

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Family

variable {ℓ : ℕ} [Fact ℓ.Prime] (D : Data ℓ) (L : List ℕ)

/-- Normalize the conductor contribution positively. Place zero represents infinity. -/
def symbolAt (v n : ℕ) : Circle :=
  fraction ℓ ((if v = D.r then character D n else 0) -
    n.factorization v • character D v)

theorem rational_reciprocity {n : ℕ} (hn : ¬ D.r ∣ n) :
    ∑ v ∈ insert D.r n.primeFactors, symbolAt D v n = 0 := by
  have h : D.r ∉ n.primeFactors := fun he => hn (Nat.dvd_of_mem_primeFactors he)
  unfold symbolAt
  rw [← map_sum,Finset.sum_sub_distrib, Finset.sum_ite_eq' _ D.r (fun _ => character D n),
    ite_eq_left (Finset.mem_insert_self ..),Finset.sum_insert h,
    Nat.factorization_eq_zero_of_not_dvd hn,zero_smul,zero_add,← reciprocity D hn,sub_self,map_zero]

def onBranch (v : ℕ) (j : Branch ℓ) : Circle :=
  symbolAt D v (mark D j ^ L.length)

theorem branch_formula (v : ℕ) (j : Branch ℓ) :
    onBranch D L v j = (if v = D.r then ↑(L.length / ℓ : ℚ) else 0) -
      (if v = mark D j then ↑(L.length / ℓ : ℚ) else 0) := by
  have hm : character D (mark D j) = 1 := by simpa using mark_pow D j 1
  rw [onBranch,symbolAt,Nat.cast_pow,mark_pow,Nat.factorization_pow,(mark_prime D j).factorization,
    Finsupp.smul_apply,Finsupp.single_apply,map_sub]
  congr 1
  · split <;> simp [fraction_nat]
  · by_cases h : v = mark D j
    · subst v
      simp [hm,nsmul_eq_mul,fraction_nat]
    · simp [h,Ne.symm h]

omit [Fact ℓ.Prime] in
theorem mark_distinct (j : Branch ℓ) : D.r ≠ mark D j := by
  intro e
  have h := mark_unit D j
  rw [← e,ZMod.natCast_self] at h
  exact h rfl

theorem branch_reciprocity (j : Branch ℓ) :
    onBranch D L D.r j + onBranch D L (mark D j) j = 0 := by
  have h := mark_distinct D j
  simp [branch_formula,h,h.symm]

def At (v : ℕ) [Fact v.Prime] (j : Branch ℓ) : Prop :=
  ∃ x : ℚ_[v], x^ℓ = (rad D L j : ℚ_[v])

omit [Fact ℓ.Prime] in
theorem local_degree_test {v : ℕ} [Fact v.Prime] {j : Branch ℓ} (P : At D L v j) :
    (ℓ : ℤ) ∣ padicValRat v (rad D L j) := by
  obtain ⟨x,hx⟩ := P
  have he := congrArg Padic.valuation hx
  rw [Padic.valuation_pow,Padic.valuation_intCast] at he
  rw [padicValRat.of_int]
  exact ⟨_,he.symm⟩

omit [Fact ℓ.Prime] in
theorem at_mark {v : ℕ} [Fact v.Prime] (j : Branch ℓ)
    (P : At D L v j) (hv : v = mark D j) : ℓ ∣ L.length := by
  have h := local_degree_test D L P
  cases j with
  | none =>
    rw [hv,mark,right_val] at h
    have he : ℓ ∣ 1 := by exact_mod_cast h
    exact dvd_trans he (one_dvd _)
  | some i =>
    rw [hv,mark,left_val,Int.natCast_dvd_natCast,Nat.dvd_add_right dvd_rfl] at h
    exact h

theorem local_evaluation {v : ℕ} [Fact v.Prime] {j : Branch ℓ} (P : At D L v j) :
    onBranch D L v j = if v = D.r then ↑(L.length / ℓ : ℚ) else 0 := by
  rw [branch_formula]
  by_cases h : v = mark D j
  · have hz := (fraction_zero ℓ L.length).mpr (at_mark D L j P h)
    simp [hz]
  · rw [ite_eq_right h,sub_zero]

theorem real_evaluation (j : Branch ℓ) : onBranch D L 0 j = 0 := by
  simp [branch_formula,D.hr.ne_zero.symm,(mark_prime D j).ne_zero.symm]

structure Adeles where
  realBranch : Branch ℓ
  realRoot : ℝ
  realEquation : realRoot^ℓ = rad D L realBranch
  branch : ℕ → Branch ℓ
  localPoint : ∀ v : ℕ, ∀ [Fact v.Prime], At D L v (branch v)

theorem adeles_exist : Nonempty (Adeles D L) := by
  classical
  obtain ⟨j,x,hx⟩ := real_point D L
  have h (v : ℕ) (hv : v.Prime) : ∃ i, @At ℓ D L v ⟨hv⟩ i := by
    let _ : Fact v.Prime := ⟨hv⟩
    exact padic_point D L v
  refine ⟨⟨j,x,hx,fun v => if hv : v.Prime then (h v hv).choose else none,?_⟩⟩
  intro v hv
  simp only [dite_eq_left hv.out]
  exact (h v hv.out).choose_spec

def pairing (P : Adeles D L) : Circle :=
  onBranch D L 0 P.realBranch + ∑ v ∈ ({D.r,D.s,D.t} : Finset ℕ), onBranch D L v (P.branch v)

theorem outside_support (P : Adeles D L) (v : ℕ) (h : v ∉ ({D.r,D.s,D.t} : Finset ℕ)) :
    onBranch D L v (P.branch v) = 0 := by
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
  rw [branch_formula]
  cases P.branch v <;> simp [mark,h]

theorem pairing_value (P : Adeles D L) : pairing D L P = ↑(L.length / ℓ : ℚ) := by
  rw [pairing,real_evaluation,zero_add,Finset.sum_eq_single D.r]
  · rw [local_evaluation D L (P.localPoint D.r),ite_eq_left rfl]
  · intro v hv hn
    have hp : v.Prime := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact D.hr
      · exact D.hs
      · exact D.ht
    let _ : Fact v.Prime := ⟨hp⟩
    rw [local_evaluation D L (P.localPoint v),ite_eq_right hn]
  · simp

theorem pairing_detects (P : Adeles D L) :
    pairing D L P = 0 ↔ Soluble D L ℚ := by
  rw [pairing_value,fraction_zero,exact_divisibility]

end Family
end OddOrderTranscendentalBrauerAndEnriquesTowers
end

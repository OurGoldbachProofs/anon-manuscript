import AlgebraicLifting.Macaulay.Matrix

/-! The graded Koszul differential in monomial coordinates. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Macaulay

open MvPolynomial Matrix Finset

variable {n : ℕ} {d : Fin n → ℕ} {R : Type*} [CommRing R]

def allowed (d : Fin n → ℕ) (b : Bool) (p : Rows d × Finset (Fin n)) :=
  p.2 ⊆ hits p.1 ∧ p.2.card % 2 = b.toNat

instance (b : Bool) (p : Rows d × Finset (Fin n)) : Decidable (allowed d b p) := by
  unfold allowed
  infer_instance

abbrev Flag (d : Fin n → ℕ) (b : Bool) := {p // allowed d b p}

def orientation (T : Finset (Fin n)) (i : Fin n) : R :=
  (-1) ^ (T.filter (· < i)).card

theorem sign_erase (T : Finset (Fin n)) (i j : Fin n)
    (hi : i ∈ T) (h : i < j) :
    orientation (R := R) (T.erase i) j * orientation T i =
    -(orientation (T.erase j) i * orientation T j) := by
  have he : (T.erase j).filter (· < i) = T.filter (· < i) := by
    ext u
    simp only [mem_filter,mem_erase]
    grind
  have ha : T.filter (· < j) = insert i ((T.erase i).filter (· < j)) := by
    ext u
    simp only [mem_filter,mem_insert,mem_erase]
    grind
  unfold orientation
  rw [he,ha,card_insert_of_notMem (by simp),pow_succ]
  ring

def boundaryStep (f : Fin n → Form n R) (i : Fin n)
    (p q : Rows d × Finset (Fin n)) : R :=
  if i ∈ q.2 ∧ p.2 = q.2.erase i then orientation q.2 i * entry f i p.1 q.1 else 0

def differential (d : Fin n → ℕ) (b c : Bool) (f : Fin n → Form n R) :
    Matrix (Flag d b) (Flag d c) R :=
  Matrix.of fun p q => ∑ i, boundaryStep f i p.val q.val

theorem step_support {b : Bool} {f : Fin n → Form n R} {i : Fin n}
    {p : Rows d × Finset (Fin n)} {q : Flag d b}
    (h : boundaryStep f i p q.val ≠ 0) : allowed d (!b) p := by
  rw [boundaryStep] at h
  split_ifs at h with he
  · rw [allowed,he.2]
    refine ⟨fun j hj => preserves (right_ne_zero_of_mul h)
      (q.property.1 (mem_erase.mp hj).2) (mem_erase.mp hj).1,?_⟩
    have hu := q.property.2
    have hv := card_erase_add_one he.1
    cases b <;> simp only [Bool.not_true,Bool.not_false,Bool.toNat_true,Bool.toNat_false] at * <;> omega
  contradiction

theorem entry_hom {f : Fin n → Form n R} (hf : ∀ i, (f i).IsHomogeneous (d i))
    {t : Rows d} {i : Fin n} (hi : i ∈ hits t) :
    (f i * monomial (t.val - Finsupp.single i (d i)) 1).IsHomogeneous (critical d) := by
  have he := congrArg Finsupp.degree (add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (hit.mp hi)))
  rw [map_add,Finsupp.degree_single] at he
  have ha : t.val.degree + 0 = critical d := layer_degree t
  rw [add_zero] at ha
  convert (hf i).mul (isHomogeneous_monomial (d := t.val - Finsupp.single i (d i)) (1 : R) rfl) using 1
  exact (he.trans ha).symm

theorem convolution {f : Fin n → Form n R} (hf : ∀ i, (f i).IsHomogeneous (d i))
    {i j : Fin n} (hij : i ≠ j) (s t : Rows d) (hi : i ∈ hits t) (hj : j ∈ hits t) :
    (∑ u : Rows d, entry f i s u * entry f j u t) =
      (f i * f j * monomial (t.val - Finsupp.single j (d j) - Finsupp.single i (d i)) 1).coeff s.val := by
  let a := Finsupp.single i (d i)
  let z := t.val - Finsupp.single j (d j)
  have ha : a ≤ z := by
    apply Finsupp.single_le_iff.mpr
    simpa [z,Finsupp.single_eq_of_ne hij] using hit.mp hi
  let p : Form n R := f j * monomial z 1
  let w := fun u : Rows d => monomial (u.val-a) (p.coeff u.val)
  have hw : ∑ u, w u = f j * monomial (z-a) 1 := by
    have hm : (monomial a 1 : Form n R) * (∑ u, w u) = p := by
      rw [Finset.mul_sum]
      refine Eq.trans ?_ (show expandLayer (fun u : Rows d => p.coeff u.val) = p by
        rw [expandLayer_clip,clip_hom (entry_hom hf hj),ite_eq_left (add_zero _)])
      apply sum_congr rfl
      intro u _
      by_cases hu : a ≤ u.val
      · unfold w
        rw [monomial_mul_monomial,one_mul,add_tsub_cancel_of_le hu]
      have hz : p.coeff u.val = 0 := by
        by_contra h
        exact hu (Finsupp.single_le_iff.mpr (hit.mp (preserves
          (show entry f j u t ≠ 0 from h) hi hij)))
      simp [w,hz]
    have hm' : (monomial a 1 : Form n R) * (f j * monomial (z-a) 1) = p := by
      rw [mul_left_comm,monomial_mul_monomial,one_mul,add_tsub_cancel_of_le ha]
    ext u
    have he := congrArg (fun z : Form n R => z.coeff (a+u)) (hm.trans hm'.symm)
    simpa [coeff_monomial_mul] using he
  rw [mul_assoc,← hw,Finset.mul_sum,coeff_sum]
  apply sum_congr rfl
  intro u _
  have he : w u = C (p.coeff u.val) * monomial (u.val-a) 1 := by rw [C_mul_monomial,mul_one]
  rw [he,mul_left_comm,coeff_C_mul,mul_comm]
  rfl

end AlgebraicLifting.Macaulay

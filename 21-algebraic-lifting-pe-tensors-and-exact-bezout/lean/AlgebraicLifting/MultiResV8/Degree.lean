import AlgebraicLifting.MultiResV8.Separate

/-! The Bézout number is attained by distinct roots of a pencil based at a split system. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResV8

open MvPolynomial Finset MixedVolume MultiResultant 

variable {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
  {τ : ι → β} {d : Option ι → β → ℕ}

open scoped Classical
variable {K : Type} [Field K] {i : Option ι}

def liftRow (b : Slot τ d i → K) (u : Index τ d) :=
  if h : u.1 = i then b (h ▸ u.2) else 0

def line (c : Index τ d → K) (b : Slot τ d i → K) (s : K) (u : Index τ d) :=
  c u + s * liftRow b u

def pencil (c : Index τ d → K) (b : Slot τ d i → K) (u : Index τ d) :=
  Polynomial.C (c u) + Polynomial.X * Polynomial.C (liftRow b u)

omit [Fintype ι] [Fintype β] in
theorem eval_pencil (c : Index τ d → K) (b : Slot τ d i → K) (s : K) (P : CoeffRing τ d) :
    Polynomial.eval s (spec (pencil c b) P) = spec (line c b s) P := by
  change Polynomial.evalRingHom s _ = _
  rw [map_spec]
  congr 2
  funext u
  simp [line,pencil,-Polynomial.X_mul_C]

theorem pencil_degree (c : Index τ d → K) (b : Slot τ d i → K) (P : CoeffRing τ d) :
    (spec (pencil c b) P).natDegree ≤ P.weightedTotalDegree (weight i) := by
  apply spec_degree
  intro u
  by_cases h : u.1 = i
  · rw [weight,ite_eq_left h,pencil]
    apply Polynomial.natDegree_add_le_of_degree_le
    · simp
    exact Polynomial.natDegree_mul_le.trans (by simp)
  simp [pencil,liftRow,h,weight]

omit [Fintype ι] [Fintype β] in
theorem line_zero (c : Index τ d → K) (b : Slot τ d i → K) : line c b 0 = c := by
  funext u
  simp [line]

theorem line_other (c : Index τ d → K) (b : Slot τ d i → K) (s : K) (x : β ⊕ ι → K)
    {j : Option ι} (hj : j ≠ i) : value (line c b s) j x = value c j x := by
  simp [value,line,liftRow,hj]

theorem line_split (t : Params ι β K) (b : Slot τ d i → K) (s : K) (p : nodes τ d i) :
    value (line (table τ d t) b s) i (point t p) =
      value (table τ d t) i (point t p) *
        (1 + s * ∑ e, b e * direction t p e) := by
  have he : value (line (table τ d t) b s) i (point t p) =
      value (table τ d t) i (point t p) + s * ∑ e, b e * term i e (point t p) := by
    simp [value,line,liftRow,add_mul,sum_add_distrib,mul_sum,mul_assoc]
  rw [he,mul_add,mul_one,mul_left_comm _ s]
  simp only [direction,← mul_div_assoc,← sum_div,mul_div_cancel₀ _ (node_ne t p)]

theorem pencil_root [Infinite K] (h : Meets τ d)
    (t : Params ι β K) (b : Slot τ d i → K) (p : nodes τ d i)
    (hb : (∑ e, b e * direction t p e) ≠ 0) :
    Polynomial.eval (-(∑ e, b e * direction t p e)⁻¹)
      (spec (pencil (table τ d t) b) (resultant τ d h)) = 0 := by
  rw [eval_pencil]
  apply resultant_zero h _ (x := point t p)
  · exact fun j => ⟨.inl j,rfl,(point_unit t p j).trans_ne one_ne_zero⟩
  intro j
  by_cases hj : j = i
  · subst j
    rw [line_split,neg_mul,inv_mul_cancel₀ hb,add_neg_cancel,mul_zero]
  rw [line_other _ _ _ _ hj]
  exact (point_value t p j).mpr hj

theorem pencil_nonzero (hd : ∀ k j, 0 < d k j) (h : Meets τ d)
    (t : Params ι β K) (b : Slot τ d i → K) :
    spec (pencil (table τ d t) b) (resultant τ d h) ≠ 0 := by
  intro he
  have hz : Polynomial.eval 0 (spec (pencil (table τ d t) b) (resultant τ d h)) = 0 :=
    by rw [he,Polynomial.eval_zero]
  rw [eval_pencil,line_zero] at hz
  obtain ⟨e,hn,_⟩ := minimal_minor (τ := τ) (d := d) t i
  obtain ⟨q,hq⟩ := resultant_dvd_minor hd h e
  apply hn
  rw [hq,map_mul,hz,zero_mul]

theorem degree_lower (hd : ∀ k j, 0 < d k j) (h : Meets τ d) (i : Option ι) :
    intersection τ d i ≤ (resultant τ d h).weightedTotalDegree (weight i) := by
  let t := params ι β ℚ
  obtain ⟨b,hi,hb⟩ := separate_nodes (τ := τ) (i := i) hd t
  let f (p : nodes τ d i) := -(∑ e, b e * direction t p e)⁻¹
  have hf : Function.Injective f := fun p q he =>
    hi (inv_injective (neg_injective he))
  rw [← node_count]
  exact (Bi.many_roots _ (pencil_nonzero hd h t b) f hf
    (fun p => pencil_root h t b p (hb p))).trans (pencil_degree _ _ _)

/-- Degree in all coefficients of equation `i`, with the other equations ordered
by interchanging the omitted label and the distinguished equation. -/
theorem multiprojective_degree (hd : ∀ k j, 0 < d k j) (h : Meets τ d) (i : Option ι) :
    (resultant τ d h).weightedTotalDegree (weight i) =
      (∏ k, ∑ j, C (d (remaining i k) j) * X j).coeff (blockPowers τ) :=
  le_antisymm (degree_upper hd h i) (degree_lower hd h i)

end AlgebraicLifting.MultiResV8

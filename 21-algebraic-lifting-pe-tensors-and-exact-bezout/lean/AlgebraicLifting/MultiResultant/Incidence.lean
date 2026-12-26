import AlgebraicLifting.MultiResultant.Forms

/-! The universal incidence substitution on the standard affine chart. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResultant

open MvPolynomial Finset MixedVolume Projective ProjectiveEq

open scoped Classical

variable {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
  {τ : ι → β} {d : Option ι → β → ℕ}
variable {R S : Type} [CommRing R] [CommRing S]

def spec (c : Index τ d → R) : CoeffRing τ d →+* R := eval₂Hom (Int.castRingHom R) c

omit [Fintype ι] [Fintype β] in
theorem map_spec (φ : R →+* S) (c : Index τ d → R) (q : CoeffRing τ d) :
    φ (spec c q) = spec (φ ∘ c) q := by
  rw [spec,map_eval₂Hom]
  have he : φ.comp (Int.castRingHom R) = Int.castRingHom S := Subsingleton.elim _ _
  rw [he]
  rfl

def key (τ : ι → β) (d : Option ι → β → ℕ) (i : Option ι) : Index τ d := ⟨i,initial τ d i⟩

/-- Solve for one coefficient in each row, in a chart where the corresponding
monomial is one. -/
def solve (k : ∀ i, Slot τ d i) (c : Index τ d → R) (x : β ⊕ ι → R) (a : Index τ d) : R :=
  if a.2 = k a.1 then
    -(∑ e ∈ univ.erase (k a.1), c ⟨a.1,e⟩ * term a.1 e x)
  else c a

theorem map_solve (φ : R →+* S) (k : ∀ i, Slot τ d i) (c : Index τ d → R) (x : β ⊕ ι → R) :
    φ ∘ solve k c x = solve k (φ ∘ c) (φ ∘ x) := by
  funext a
  simp only [Function.comp_apply,solve]
  split <;> simp [map_term]

theorem solve_value (k : ∀ i, Slot τ d i) (c : Index τ d → R) (x : β ⊕ ι → R) (i : Option ι)
    (hk : term i (k i) x = 1) :
    value (solve k c x) i x = 0 := by
  unfold value
  rw [← add_sum_erase _ _ (mem_univ (k i)), hk, mul_one]
  have h (e) (he : e ∈ univ.erase (k i)) : solve k c x ⟨i,e⟩ = c ⟨i,e⟩ :=
    ite_eq_right (mem_erase.mp he).1
  rw [sum_congr rfl fun e he => congrArg (· * term i e x) (h e he)]
  simp [solve]

theorem solve_of_zero (k : ∀ i, Slot τ d i) (c : Index τ d → R) (x : β ⊕ ι → R) (i : Option ι)
    (hk : term i (k i) x = 1) (hz : value c i x = 0) (e : Slot τ d i) :
    solve k c x ⟨i,e⟩ = c ⟨i,e⟩ := by
  by_cases he : e = k i
  · subst e
    unfold value at hz
    rw [← add_sum_erase _ _ (mem_univ (k i)),hk,mul_one] at hz
    simpa [solve] using (eq_neg_of_add_eq_zero_left hz).symm
  exact ite_eq_right he

abbrev Parameters (τ : ι → β) (d : Option ι → β → ℕ) := MvPolynomial (Index τ d ⊕ ι) ℤ

def chart (τ : ι → β) (d : Option ι → β → ℕ) : β ⊕ ι → Parameters τ d := Sum.elim (fun _ => 1) (X ∘ Sum.inr)

def generic (τ : ι → β) (d : Option ι → β → ℕ) : Index τ d → Parameters τ d :=
  solve (initial τ d) (X ∘ Sum.inl) (chart τ d)

def incidence (τ : ι → β) (d : Option ι → β → ℕ) : CoeffRing τ d →+* Parameters τ d := spec (generic τ d)

theorem generic_zero (τ : ι → β) (d : Option ι → β → ℕ) (i : Option ι) :
    value (generic τ d) i (chart τ d) = 0 :=
  solve_value _ _ _ _ (term_initial _ (fun _ => rfl) _)

theorem incidence_vanishes {q : CoeffRing τ d} (hq : incidence τ d q = 0)
    (c : Index τ d → R) (x : β ⊕ ι → R) (hx : ∀ j, x (.inl j) = 1)
    (hz : ∀ i, key τ d i ∈ q.vars → value c i x = 0) : spec c q = 0 := by
  let φ := eval₂Hom (Int.castRingHom R) (Sum.elim c (x ∘ Sum.inr))
  have he : φ ∘ chart τ d = x := by
    funext i
    cases i <;> simp [φ,chart,hx]
  have hf : φ ∘ X ∘ Sum.inl = c := by ext; simp [φ]
  have h := congrArg φ hq
  rw [map_zero,incidence,map_spec,generic,map_solve,he,hf] at h
  refine Eq.trans (eval₂Hom_congr' rfl ?_ rfl) h
  rintro ⟨i,e⟩ hi _
  by_cases ha : e = initial τ d i
  · subst e
    exact (solve_of_zero _ _ _ i (term_initial _ hx _) (hz i hi) _).symm
  exact (ite_eq_right ha).symm

variable {K : Type} [Field K]

theorem value_rescale (c : Index τ d → K) (i : Option ι) (u : β → K) (x : β ⊕ ι → K) :
    value c i (rescale (Sum.elim id τ) u x) = (∏ j, u j ^ d i j) * value c i x := by
  simpa only [eval_form] using (homogeneous c i).eval_rescale u x

theorem chart_vanishes {q : CoeffRing τ d} (hq : incidence τ d q = 0)
    (c : Index τ d → K) (x : β ⊕ ι → K) (hx : ∀ j, x (.inl j) ≠ 0)
    (hz : ∀ i, key τ d i ∈ q.vars → value c i x = 0) : spec c q = 0 := by
  apply incidence_vanishes hq c (rescale (Sum.elim id τ) (fun j => (x (.inl j))⁻¹) x)
  · exact fun j => inv_mul_cancel₀ (hx j)
  intro i hi
  rw [value_rescale,hz i hi,mul_zero]

end AlgebraicLifting.MultiResultant

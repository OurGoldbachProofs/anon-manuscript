import AlgebraicLifting.EffectiveNS.BiForms

/-! The universal incidence substitution on the standard affine chart. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.EffectiveNS.Biprojective

open MvPolynomial Finset MixedVolume Projective ProjectiveEq

variable {d : Degrees} {R S : Type} [CommRing R] [CommRing S]

def spec (c : Index d → R) : CoeffRing d →+* R := eval₂Hom (Int.castRingHom R) c

theorem map_spec (φ : R →+* S) (c : Index d → R) (q : CoeffRing d) :
    φ (spec c q) = spec (φ ∘ c) q := by
  rw [spec,map_eval₂Hom]
  have he : φ.comp (Int.castRingHom R) = Int.castRingHom S := Subsingleton.elim _ _
  rw [he]
  rfl

def key (d : Degrees) (i : Fin 3) : Index d := ⟨i,0⟩

/-- Solve for one coefficient in each row, in a chart where the corresponding
monomial is one. -/
def solve (k : ∀ i, Slot d i) (c : Index d → R) (x : Coord → R) (a : Index d) : R :=
  if a.2 = k a.1 then
    -(∑ e ∈ univ.erase (k a.1), c ⟨a.1,e⟩ * term d a.1 e x)
  else c a

theorem map_solve (φ : R →+* S) (k : ∀ i, Slot d i) (c : Index d → R) (x : Coord → R) :
    φ ∘ solve k c x = solve k (φ ∘ c) (φ ∘ x) := by
  funext a
  simp only [Function.comp_apply,solve]
  split <;> simp [map_term]

theorem solve_value (k : ∀ i, Slot d i) (c : Index d → R) (x : Coord → R) (i : Fin 3)
    (hk : term d i (k i) x = 1) :
    value (solve k c x) i x = 0 := by
  unfold value
  rw [← add_sum_erase _ _ (mem_univ (k i)), hk, mul_one]
  have h (e) (he : e ∈ univ.erase (k i)) : solve k c x ⟨i,e⟩ = c ⟨i,e⟩ :=
    ite_eq_right (mem_erase.mp he).1
  rw [sum_congr rfl fun e he => congrArg (· * term d i e x) (h e he)]
  simp [solve]

theorem solve_of_zero (k : ∀ i, Slot d i) (c : Index d → R) (x : Coord → R) (i : Fin 3)
    (hk : term d i (k i) x = 1) (hz : value c i x = 0) (e : Slot d i) :
    solve k c x ⟨i,e⟩ = c ⟨i,e⟩ := by
  by_cases he : e = k i
  · subst e
    unfold value at hz
    rw [← add_sum_erase _ _ (mem_univ (k i)),hk,mul_one] at hz
    simpa [solve] using (eq_neg_of_add_eq_zero_left hz).symm
  exact ite_eq_right he

abbrev Parameters (d : Degrees) := MvPolynomial (Index d ⊕ Fin 2) ℤ

def chart (d : Degrees) : Coord → Parameters d := Sum.elim (fun _ => 1) (X ∘ Sum.inr)

def generic (d : Degrees) : Index d → Parameters d :=
  solve (fun _ => 0) (X ∘ Sum.inl) (chart d)

def incidence (d : Degrees) : CoeffRing d →+* Parameters d := spec (generic d)

theorem generic_zero (d : Degrees) (i : Fin 3) :
    value (generic d) i (chart d) = 0 :=
  solve_value _ _ _ _ (by simp [term,chart])

theorem incidence_vanishes {q : CoeffRing d} (hq : incidence d q = 0)
    (c : Index d → R) (x : Coord → R) (hx : ∀ j, x (.inl j) = 1)
    (hz : ∀ i, key d i ∈ q.vars → value c i x = 0) : spec c q = 0 := by
  let φ := eval₂Hom (Int.castRingHom R) (Sum.elim c (x ∘ Sum.inr))
  have he : φ ∘ chart d = x := by
    funext i
    cases i <;> simp [φ,chart,hx]
  have hf : φ ∘ X ∘ Sum.inl = c := by ext; simp [φ]
  have h := congrArg φ hq
  rw [map_zero,incidence,map_spec,generic,map_solve,he,hf] at h
  refine Eq.trans (eval₂Hom_congr' rfl ?_ rfl) h
  rintro ⟨i,e⟩ hi _
  by_cases ha : e = 0
  · subst e
    exact (solve_of_zero _ _ _ i (by simp [term,hx]) (hz i hi) _).symm
  exact (ite_eq_right ha).symm

variable {K : Type} [Field K]

theorem value_rescale (c : Index d → K) (i : Fin 3) (u : Fin 2 → K) (x : Coord → K) :
    value c i (rescale (Sum.elim id id) u x) = (∏ j, u j ^ d i j) * value c i x := by
  simpa only [eval_form] using (homogeneous c i).eval_rescale u x

theorem chart_vanishes {q : CoeffRing d} (hq : incidence d q = 0)
    (c : Index d → K) (x : Coord → K) (hx : ∀ j, x (.inl j) ≠ 0)
    (hz : ∀ i, key d i ∈ q.vars → value c i x = 0) : spec c q = 0 := by
  apply incidence_vanishes hq c (rescale (Sum.elim id id) (fun j => (x (.inl j))⁻¹) x)
  · exact fun j => inv_mul_cancel₀ (hx j)
  intro i hi
  rw [value_rescale,hz i hi,mul_zero]

end AlgebraicLifting.EffectiveNS.Biprojective

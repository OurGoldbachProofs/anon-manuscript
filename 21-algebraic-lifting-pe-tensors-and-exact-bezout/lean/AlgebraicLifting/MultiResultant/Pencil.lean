import AlgebraicLifting.MultiResultant.Grid

/-! Single-variable degree detected by a pencil of coefficients. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResultant

namespace Bi

open MvPolynomial Finset MixedVolume EffectiveNS.Biprojective

variable {d : Degrees} {K : Type} [Field K]

theorem separate [Infinite K] {I J : Type} [Fintype I] [Fintype J]
    (v : I → J → K) (hv : Function.Injective v) :
    ∃ b : J → K, Function.Injective fun p => ∑ z, b z * v p z := by
  classical
  let S := {p : I × I // p.1 ≠ p.2}
  let w (s : S) := v s.val.1 - v s.val.2
  have hw (s : S) (_ : Unit) : ∃ z : J, () = () ∧ w s z ≠ 0 := by
    obtain ⟨z,hz⟩ := Function.ne_iff.mp (hv.ne s.property)
    exact ⟨z,rfl,sub_ne_zero.mpr hz⟩
  obtain ⟨b,hb⟩ := avoidHyperplanes (fun _ : J => ()) w hw
  refine ⟨b,fun p q hpq => ?_⟩
  by_contra hn
  have he := hb ⟨(p,q),hn⟩ ()
  apply he
  simpa [chartSum,blockWeight,w,mul_sub,sum_sub_distrib,sub_eq_zero] using hpq

variable {i : Fin 3}

theorem term_ne_zero {x : Fin 2 → K} (hx : ∀ l, x l ≠ 0) (e : Slot d i) :
    term d i e (point x) ≠ 0 := by
  simp [term,point,hx]

theorem normalized_injective (hd : ∀ i j, 0 < d i j) (e : Slot d i)
    {I : Type} {x : I → Fin 2 → K} (hx : Function.Injective x) (hn : ∀ p l, x p l ≠ 0) :
    Function.Injective fun p (f : Slot d i) =>
      term d i f (point (x p)) / term d i e (point (x p)) := by
  intro p q h
  have he : term d i e (point (x p)) = term d i e (point (x q)) := by
    have he := congrFun h 0
    dsimp only at he
    rw [show term d i 0 (point (x p)) = 1 from by simp [term,point],
      show term d i 0 (point (x q)) = 1 from by simp [term,point]] at he
    simpa only [one_div, inv_inj] using he
  have hf (f : Slot d i) : term d i f (point (x p)) = term d i f (point (x q)) := by
    have ht := congrFun h f
    dsimp only at ht
    rw [he] at ht
    exact (div_left_inj₀ (term_ne_zero (hn q) e)).mp ht
  apply hx
  funext l
  fin_cases l
  · simpa [term,point] using hf (⟨1,Nat.succ_lt_succ (hd i 0)⟩,0)
  simpa [term,point] using hf (0,⟨1,Nat.succ_lt_succ (hd i 1)⟩)

def line (c : Index d → K) (u : Index d) (t : K) (z : Index d) :=
  c z + if u = z then t else 0

def pencil (c : Index d → K) (u : Index d) (z : Index d) :=
  Polynomial.C (c z) + if u = z then Polynomial.X else 0

theorem eval_pencil (c : Index d → K) (u : Index d) (t : K) (P : CoeffRing d) :
    Polynomial.eval t (spec (pencil c u) P) = spec (line c u t) P := by
  change Polynomial.evalRingHom t _ = _
  rw [map_spec]
  congr 2
  funext z
  by_cases h : u = z <;> simp [pencil,line,h]

theorem degree_pencil (c : Index d → K) (u : Index d) (P : CoeffRing d) :
    (spec (pencil c u) P).natDegree ≤ P.degreeOf u := by
  have hg (m : Index d →₀ ℕ) :
      (∏ z, pencil c u z ^ m z).natDegree ≤ m u := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    rw [Fintype.sum_eq_single u]
    · rw [Polynomial.natDegree_pow]
      exact (Nat.mul_le_mul_left _ (show (pencil c u u).natDegree ≤ 1 by
        simp only [pencil,ite_true]
        exact (Polynomial.natDegree_add_le _ _).trans (by simp))).trans (by simp)
    intro z hz
    simp [pencil,Ne.symm hz,Polynomial.natDegree_pow]
  conv => lhs; rw [P.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [spec,eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp)]
  exact Polynomial.natDegree_mul_le.trans (by
    simpa using (hg m).trans (le_degreeOf_of_mem_support u hm))

theorem many_roots {I : Type} [Fintype I] (P : Polynomial K) (hp : P ≠ 0)
    (t : I → K) (ht : Function.Injective t) (hz : ∀ p, Polynomial.eval (t p) P = 0) :
    Fintype.card I ≤ P.natDegree := by
  classical
  have hu : univ.image t ⊆ P.roots.toFinset := by
    intro y hy
    obtain ⟨p,_,rfl⟩ := mem_image.mp hy
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (hz p))
  have h := (card_le_card hu).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
  rwa [card_image_of_injective _ ht,card_univ] at h

theorem value_line (c : Index d → K) (e : Slot d i) (t : K) (x : Coord → K) :
    value (line c ⟨i,e⟩ t) i x = value c i x + t * term d i e x := by
  simp [value,line,add_mul,sum_add_distrib,ite_mul]

theorem value_other (c : Index d → K) (e : Slot d i) (t : K) (x : Coord → K)
    {j : Fin 3} (hj : i ≠ j) :
    value (line c ⟨i,e⟩ t) j x = value c j x := by
  simp [value,line,hj]

end Bi

end AlgebraicLifting.MultiResultant

import AlgebraicLifting.MultiResultant.Pencil

/-! Exact lower bound on each variable degree, using translated coordinate
lines through the space of split systems. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResultant

namespace Bi

open MvPolynomial Finset MixedVolume EffectiveNS.Biprojective

variable {d : Degrees} {K : Type} [Field K]

variable {i j k : Fin 3}

def intercept (c : Index d → K) (e : Slot d i) (x : Fin 2 → K) :=
  -(value c i (point x) / term d i e (point x))

theorem intercept_iff (c : Index d → K) (e : Slot d i) (t : K) (x : Fin 2 → K)
    (hx : ∀ l, x l ≠ 0) :
    value (line c ⟨i,e⟩ t) i (point x) = 0 ↔ t = intercept c e x := by
  rw [intercept,value_line,← neg_div,eq_div_iff (term_ne_zero hx e)]
  exact add_eq_zero_iff_eq_neg'

theorem fin_three (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (l : Fin 3) :
    l = i ∨ l = j ∨ l = k := by omega

theorem pencil_iff [IsAlgClosed K] (hd : ∀ i j, 0 < d i j)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {a : Roots d → K} (ha : Function.Injective a) (hn : ∀ r, a r ≠ 0)
    (c : Index d → K) (hj : ∀ f, c ⟨j,f⟩ = splitTable a ⟨j,f⟩)
    (hk : ∀ f, c ⟨k,f⟩ = splitTable a ⟨k,f⟩) (e : Slot d i) (t : K) :
    Polynomial.eval t (spec (pencil c ⟨i,e⟩) (resultant d (meets_of_pos hd))) = 0 ↔
      ∃ p : Grid d j k, t = intercept c e (nodes a p) := by
  rw [eval_pencil,resultant_iff]
  have hj' (x) : value (line c ⟨i,e⟩ t) j x = value (splitTable a) j x := by
    rw [value_other _ _ _ _ hij]
    simp only [value,hj]
  have hk' (x) : value (line c ⟨i,e⟩ t) k x = value (splitTable a) k x := by
    rw [value_other _ _ _ _ hik]
    simp only [value,hk]
  constructor
  · rintro ⟨x,hx,hz⟩
    obtain ⟨p,hp⟩ := nodes_complete hjk ha hx ((hj' _).symm.trans (hz j))
      ((hk' _).symm.trans (hz k))
    refine ⟨p,(intercept_iff _ _ _ _ (nodes_ne_zero hn p)).mp ?_⟩
    rw [← hp,value_rescale,hz,mul_zero]
  rintro ⟨p,hp⟩
  refine ⟨_,point_admissible (nodes a p),fun l => ?_⟩
  rcases fin_three hij hik hjk l with h|h|h
  · rw [h]
    exact (intercept_iff _ _ _ _ (nodes_ne_zero hn p)).mpr hp
  · rw [h,hj']
    exact (nodes_zero a p).1
  rw [h,hk']
  exact (nodes_zero a p).2

/-- Keeping the two split equations, make the ratios in the remaining equation
distinct at all intersection points. -/
theorem separating_row [Infinite K] (hd : ∀ i j, 0 < d i j)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {a : Roots d → K} (ha : Function.Injective a) (hn : ∀ r, a r ≠ 0) (e : Slot d i) :
    ∃ c : Index d → K, (∀ f, c ⟨j,f⟩ = splitTable a ⟨j,f⟩) ∧
      (∀ f, c ⟨k,f⟩ = splitTable a ⟨k,f⟩) ∧
      Function.Injective fun p : Grid d j k => intercept c e (nodes a p) := by
  obtain ⟨b,hb⟩ := separate _ (normalized_injective hd e
    (nodes_injective hjk ha) (nodes_ne_zero hn))
  let c (u : Index d) := if h : u.1 = i then b (h ▸ u.2) else splitTable a u
  have he (f : Slot d i) : c ⟨i,f⟩ = b f := by simp [c]
  refine ⟨c,fun f => by simp [c,hij.symm],fun f => by simp [c,hik.symm],?_⟩
  intro p q hpq
  apply hb
  simpa only [intercept,value,he,sum_div,neg_inj,mul_div_assoc] using hpq

theorem roots_exist (d : Degrees) :
    ∃ a : Roots d → AlgebraicClosure ℚ, Function.Injective a ∧ ∀ r, a r ≠ 0 := by
  let b := Fintype.equivFin (Roots d)
  refine ⟨fun r => ((b r).val.succ : AlgebraicClosure ℚ),fun p q h => ?_,fun r => ?_⟩
  · exact b.injective (Fin.ext (Nat.succ.inj (Nat.cast_injective h)))
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)

theorem degree_lower (hd : ∀ i j, 0 < d i j) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (e : Slot d i) :
    d j 0 * d k 1 + d k 0 * d j 1 ≤ (resultant d (meets_of_pos hd)).degreeOf ⟨i,e⟩ := by
  obtain ⟨a,ha,hn⟩ := roots_exist d
  obtain ⟨c,hj,hk,ht⟩ := separating_row hd hij hik hjk ha hn e
  let P := spec (pencil c ⟨i,e⟩) (resultant d (meets_of_pos hd))
  have h := pencil_iff hd hij hik hjk ha hn c hj hk e
  have hp : P ≠ 0 := by
    intro hz
    obtain ⟨t,ht⟩ := (Set.finite_range
      (fun p : Grid d j k => intercept c e (nodes a p))).exists_notMem
    obtain ⟨p,he⟩ := (h t).mp (show Polynomial.eval t P = 0 by rw [hz,Polynomial.eval_zero])
    exact ht ⟨p,he.symm⟩
  have hr := many_roots P hp _ ht (fun p => (h _).mpr ⟨p,rfl⟩)
  simpa only [Grid,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] using
    hr.trans (degree_pencil c ⟨i,e⟩ (resultant d (meets_of_pos hd)))

end Bi

end AlgebraicLifting.MultiResultant

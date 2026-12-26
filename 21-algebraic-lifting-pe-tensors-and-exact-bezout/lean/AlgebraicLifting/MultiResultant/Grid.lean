import AlgebraicLifting.EffectiveNS.BiResultant

/-! A transverse intersection of two split curves. The two grids are disjoint,
all coordinates are nonzero, and no further projective points occur. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResultant

namespace Bi

open MvPolynomial Finset MixedVolume EffectiveNS.Biprojective

variable {d : Degrees} {K : Type} [Field K]

abbrev Roots (d : Degrees) := Σ i, Σ j, Fin (d i j)
abbrev Grid (d : Degrees) (j k : Fin 3) :=
  Fin (d j 0) × Fin (d k 1) ⊕ Fin (d k 0) × Fin (d j 1)

def splitForm (a : Roots d → K) (i : Fin 3) : MvPolynomial Coord K :=
  ∏ l, ∏ r : Fin (d i l), (X (.inr l) - C (a ⟨i,l,r⟩) * X (.inl l))

theorem split_homogeneous (a : Roots d → K) (i : Fin 3) :
    BlockHomogeneous (Sum.elim id id) (d i) (splitForm a i) := by
  intro j
  let w := blockWeight (Sum.elim (id : Fin 2 → Fin 2) id) j
  have hx := isWeightedHomogeneous_X K w
  have hs (l : Fin 2) :
      IsWeightedHomogeneous w
        (∏ r : Fin (d i l), (X (.inr l) - C (a ⟨i,l,r⟩) * X (.inl l)))
        (d i l * (if l = j then 1 else 0)) := by
    have he : d i l * (if l = j then 1 else 0) =
        ∑ _ : Fin (d i l), w (.inr l) := by by_cases h : l = j <;> simp [w,blockWeight,h]
    rw [he]
    apply IsWeightedHomogeneous.prod
    intro r _
    apply IsWeightedHomogeneous.sub
    · exact hx (.inr l)
    apply IsWeightedHomogeneous.C_mul
    exact hx (.inl l)
  unfold splitForm
  have he : (∑ l, d i l * (if l = j then 1 else 0)) = d i j := by simp
  rw [← he]
  exact IsWeightedHomogeneous.prod _ _ _ (fun l _ => hs l)

def splitTable (a : Roots d → K) := coefficients d (splitForm a)

theorem split_zero (a : Roots d → K) (i : Fin 3) (x : Coord → K) :
    value (splitTable a) i x = 0 ↔
      ∃ l r, x (.inr l) = a ⟨i,l,r⟩ * x (.inl l) := by
  rw [← eval_form, splitTable,form_coefficients (split_homogeneous a)]
  simp [splitForm,prod_eq_zero_iff,sub_eq_zero]

def point (x : Fin 2 → K) : Coord → K := Sum.elim (fun _ => 1) x

theorem point_admissible (x : Fin 2 → K) : Admissible (point x) :=
  fun l => ⟨.inl l,rfl,one_ne_zero⟩

variable {j k : Fin 3}

def nodes (a : Roots d → K) (p : Grid d j k) : Fin 2 → K :=
  Sum.elim (fun q => ![a ⟨j,0,q.1⟩, a ⟨k,1,q.2⟩])
    (fun q => ![a ⟨k,0,q.1⟩, a ⟨j,1,q.2⟩]) p

omit [Field K] in
theorem nodes_injective (hjk : j ≠ k) {a : Roots d → K} (ha : Function.Injective a) :
    Function.Injective (nodes (j := j) (k := k) a) := by
  rintro (x|x) (y|y) h
  all_goals
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [nodes,ha.eq_iff,hjk,Ne.symm hjk] at h0 h1
  all_goals simp [Prod.ext h0 h1]

theorem nodes_ne_zero {a : Roots d → K} (ha : ∀ r, a r ≠ 0) (p : Grid d j k) (l : Fin 2) :
    nodes a p l ≠ 0 := by
  cases p <;> fin_cases l <;> exact ha _

theorem nodes_zero (a : Roots d → K) (p : Grid d j k) :
    value (splitTable a) j (point (nodes a p)) = 0 ∧
      value (splitTable a) k (point (nodes a p)) = 0 := by
  rw [split_zero,split_zero]
  cases p with
  | inl q =>
    exact ⟨⟨0,q.1,(mul_one _).symm⟩,⟨1,q.2,(mul_one _).symm⟩⟩
  | inr q =>
    exact ⟨⟨1,q.2,(mul_one _).symm⟩,⟨0,q.1,(mul_one _).symm⟩⟩

theorem ratio {x : Coord → K} (hx : Admissible x) {l} {u : K}
    (h : x (.inr l) = u * x (.inl l)) :
    x (.inl l) ≠ 0 ∧ (x (.inl l))⁻¹ * x (.inr l) = u := by
  have hn : x (.inl l) ≠ 0 := by
    intro he
    obtain ⟨r,hr,hr'⟩ := hx l
    cases r with
    | inl v => exact hr' ((show v = l from hr) ▸ he)
    | inr v =>
      rw [he,mul_zero] at h
      exact hr' ((show v = l from hr) ▸ h)
  exact ⟨hn,by rw [h,mul_left_comm,inv_mul_cancel₀ hn,mul_one]⟩

theorem nodes_complete (hjk : j ≠ k) {a : Roots d → K} (ha : Function.Injective a)
    {x : Coord → K} (hx : Admissible x) (hj : value (splitTable a) j x = 0)
    (hk : value (splitTable a) k x = 0) :
    ∃ p : Grid d j k,
      rescale (Sum.elim id id) (fun l => (x (.inl l))⁻¹) x = point (nodes a p) := by
  obtain ⟨l,r,hr⟩ := (split_zero _ _ _).mp hj
  obtain ⟨m,s,hs⟩ := (split_zero _ _ _).mp hk
  obtain ⟨hu,hv⟩ := ratio hx hr
  obtain ⟨hw,hz⟩ := ratio hx hs
  have hne : l ≠ m := by
    intro he
    subst m
    exact hjk (congrArg Sigma.fst (ha (hv.symm.trans hz)))
  fin_cases l <;> fin_cases m
  · exact (hne rfl).elim
  · refine ⟨.inl (r,s),?_⟩
    funext i
    cases i with
    | inl b => fin_cases b; exact inv_mul_cancel₀ hu; exact inv_mul_cancel₀ hw
    | inr b => fin_cases b; exact hv; exact hz
  · refine ⟨.inr (s,r),?_⟩
    funext i
    cases i with
    | inl b => fin_cases b; exact inv_mul_cancel₀ hw; exact inv_mul_cancel₀ hu
    | inr b => fin_cases b; exact hz; exact hv
  exact (hne rfl).elim

end Bi

end AlgebraicLifting.MultiResultant

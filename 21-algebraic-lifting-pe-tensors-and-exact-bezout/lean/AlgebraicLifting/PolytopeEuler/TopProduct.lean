import AlgebraicLifting.PolytopeEuler.Symmetry

/-! A product of all distinct walls at a roof vertex is nonzero in
the volume pairing. Expose the vertex as the unique last shell and
straighten the positive diagonal volume of the central facet. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.PolytopeEuler

open Module Finset Filter Topology
open scoped Classical Pointwise
open AlgebraicLifting.LogConcave LogConcave.Fan HStar
namespace Star

variable {d : ℕ}
variable {s a t : Finset (Fin d → ℝ)} {o : (Fin d → ℝ)}


open Cap Function
variable {B : TopFan s o} {x : V d} {q : U d}

theorem last_direction (c : Context s o) (hx : x ∈ B.roof) :
    ∃ q, Direction B q ∧ B.negative q x = outer B x := by
  obtain ⟨u,_,hu,_⟩ := directions c B
  let w := ∑ i ∈ outer B x, B.D.L i
  have hw (i) (hi : i ∈ outer B x) : w (B.dualRow x i) = 1 := by
    unfold w
    rw [LinearMap.sum_apply,sum_eq_single_of_mem i hi]
    · rw [B.dual_delta ((B.mem_roof _).mp hx).1 (mem_outer.mp hi).2.2,ite_eq_left rfl]
    intro j hj hne
    rw [B.dual_delta ((B.mem_roof _).mp hx).1 (mem_outer.mp hj).2.2,ite_eq_right hne]
  let G := Σ y : B.roof, B.marks y.val
  let f : G → ℝ := fun y => u (B.dualRow y.1.val y.2.val) / w (B.dualRow y.1.val y.2.val)
  obtain ⟨m,hm⟩ := (Set.finite_range f).bddAbove
  let v := u - (m+1) • w
  have hlt (y) (hy : y ∈ B.roof) (i) (hi : i ∈ active B.D.L B.h y) :
      u (B.dualRow y i) / w (B.dualRow y i) < m+1 :=
    lt_of_le_of_lt (hm (Set.mem_range_self (f := f) ⟨⟨y,hy⟩,⟨i,(B.mem_marks y i).mpr hi⟩⟩))
      (lt_add_one _)
  have ht : B.transverse v := by
    intro y hy i hi
    unfold v
    rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,sub_ne_zero]
    by_cases he : w (B.dualRow y i) = 0
    · rw [he,mul_zero]
      exact hu.trans y hy i hi
    exact fun e => (hlt y hy i hi).ne ((div_eq_iff he).mpr e)
  obtain ⟨r,hr,_⟩ := directions_of c ht
  refine ⟨_,hr,Subset.antisymm (hr.subset hx) ?_⟩
  intro i hi
  have ha := (mem_outer.mp hi).2.2
  have h := hlt x hx i ha
  rw [hw i hi,div_one] at h
  refine (B.negative_iff _ _ _).mpr ⟨ha,?_⟩
  rw [shifted_outer c _ _ hx hi]
  unfold v
  rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,hw _ hi,mul_one]
  exact sub_neg.mpr h

def slots (d : ℕ) := (univ : Finset (Idx d)).erase 0

theorem slots_card (d : ℕ) : (slots d).card = d := by
  rw [slots,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,Nat.add_sub_cancel]

theorem slots_mem (j : Idx d) : j ∈ slots d ↔ j ≠ 0 := by simp [slots]

def central (B : TopFan s o) : B.Test :=
  ⟨Fin.cons (atom (some none)) (fun _ => B.h), none, B.centre_mem,rfl⟩

theorem central_positive (p : ChamberPolar B.D) :
    0 < entry (B := B) p (slots d) (fun _ => B.h) (central B) := by
  obtain ⟨e,he,hf⟩ := p.facet_representation ⟨B.h,B.mem⟩ (some none)
  have f := ChamberPolar.facet_family he
  have h := hf (fun _ => B.h) (fun _ => B.mem)
  have ha : (slots d).piecewise (fun _ => B.h) (central B).val =
      Fin.cons (atom (some none)) (fun _ => B.h) := by
    funext j
    cases j using Fin.cases with
    | zero => rw [piecewise_eq_of_notMem _ _ _ (by simp [slots])]; rfl
    | succ j => rw [piecewise_eq_of_mem _ _ _ ((slots_mem _).mpr (Fin.succ_ne_zero _)),Fin.cons_succ]
  rw [entry,ha]
  exact lt_of_lt_of_eq (mul_pos (facetFactor_pos _)
    (f.positive ⟨B.h,B.mem⟩ _ (fun _ => B.mem))) h.symm

theorem top_nonzero (c : Context s o) (p : ChamberPolar B.D) (hx : x ∈ B.roof)
    (a : Word d (Index s)) (ha : a 0 = some none) (him : (slots d).image a = outer B x) :
    p.T (atoms a) ≠ 0 := by
  obtain ⟨q,hq,he⟩ := last_direction c hx
  have h₁ : (B.layer q d).card = 1 := by
    have h₂ := symmetric_layers c B d (le_refl _)
    rw [Nat.sub_self,h_zero,shell_coeff c hq] at h₂
    exact_mod_cast h₂
  have hv : ∀ y ∈ B.layer q (slots d).card, y = x := by
    rw [slots_card]
    have hm : x ∈ B.layer q d := mem_filter.mpr ⟨hx,he ▸ c.outer_card hx⟩
    obtain ⟨z,hz⟩ := card_eq_one.mp h₁
    rw [hz] at hm ⊢
    exact fun _ hy => (mem_singleton.mp hy).trans (mem_singleton.mp hm).symm
  have he' : (slots d).piecewise (atoms a) (central B).val = atoms a := by
    funext j
    by_cases hj : j = 0
    · subst j
      rw [piecewise_eq_of_notMem _ _ _ (by simp [slots])]
      change atom (some none) = atom (a 0)
      rw [ha]
    rw [piecewise_eq_of_mem _ _ _ ((slots_mem _).mpr hj)]
  intro hz
  let ev : (B.Test → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (central B)
  have hle : rowSpace (B := B) p (slots d) q ≤ LinearMap.ker ev := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨y,rfl⟩
    change standardRow p (slots d) q y (central B) = 0
    have hy : (slots d).image a = B.negative q y.val := by rw [hv _ y.property,him,he]
    unfold standardRow
    rw [← order_entry p a _ hy,entry,he',hz]
  have h₀ := hle (entry_mem p hq.down hq.trans
    (show 0 ∉ slots d by simp [slots]) (fun _ => B.h))
  exact (central_positive (B := B) p).ne' (LinearMap.mem_ker.mp h₀)

end Star
end AlgebraicLifting.PolytopeEuler


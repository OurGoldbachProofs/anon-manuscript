import AlgebraicLifting.PolytopeEuler.Shift

/-! Dual h-vectors of arbitrary simple convex polytopes. The input is
only the vertex list and its facet-incidence bound. The origin may be
outside the polytope. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.PolytopeEuler

open Module Finset Filter Topology

open scoped Classical Pointwise
open AlgebraicLifting.LogConcave LogConcave.Fan
open PolarPair
attribute [local instance] PolarPair.decV
variable {n : ℕ} {s t a : Finset (V n)}

theorem simplex_independent (ha : a.card = dim a + 1) :
    AffineIndepOn ℝ id (a : Set (V n)) := by
  have hr : Set.range (fun x : ↥a => x.val) = (a : Set (V n)) := by ext; simp
  have hc : Fintype.card ↥a = dim a + 1 := (Fintype.card_coe a).trans ha
  apply (affineIndependent_iff_finrank_vectorSpan_eq ℝ (fun x : ↥a => x.val) hc).mpr
  rw [hr,dim]

theorem dual_simplicial (h : Paired s t) (hs : Simple s) (ht : Reduced t) : Simplicial t := by
  refine ⟨ht,fun a ha => ?_⟩
  obtain ⟨b,hb,hsub,he⟩ := extends_to_facet h.symm.nonempty ha
  rw [h.symm.size] at he
  obtain ⟨hu,hu'⟩ := h.symm.duality hb
  have hd := h.symm.rank ht hb
  obtain ⟨x,hx⟩ := zero_dim (face_nonempty h.nonempty (mem_erase.mp hu).2) (by omega)
  have hx' : x ∈ s := face_sub (mem_erase.mp hu).2 (hx.symm ▸ mem_singleton_self x)
  have he' := h.facet_size hs.reduced ht hx'
  rw [← hx,hu',hx] at he'
  have hn := hs.incident x hx'
  rw [h.size,Nat.add_sub_cancel] at hn
  have hb' := dim_card (face_nonempty h.symm.nonempty (mem_erase.mp hb).2)
  have hi : AffineIndepOn ℝ id (a : Set (V n)) :=
    (simplex_independent (a := b) (by omega)).mono hsub
  have hm := face_nonempty h.symm.nonempty (mem_erase.mp ha).2
  have hdim := hi.finrank_vectorSpan a.finite_toSet (coe_nonempty.mpr hm)
  rw [Set.ncard_coe_finset] at hdim
  rw [dim,hdim,Nat.sub_add_cancel (card_pos.mpr hm)]

/-- h-polynomial of a simple polytope, using codimensions. -/
def dualH (s : Finset (V n)) :=
  hTerm (n+1) 0 + ∑ i ∈ range (n+1), (f s (n-i)) • hTerm (n+1) (i+1)

def dualNumber (s : Finset (V n)) (k : ℕ) := (dualH s).coeff k

theorem dual_realization (hs : Simple s) (hi : (interior (hull s)).Nonempty) :
    ∃ t : Finset (V n), Simplicial t ∧ (interior (hull t)).Nonempty ∧
      dualH s = hPoly t := by
  obtain ⟨o,ho⟩ := hi
  have hz : 0 ∈ interior (hull (shift (-o) s)) := by
    rw [hull,shift_set,convexHull_vadd,interior_vadd]
    exact Set.mem_vadd_set.mpr ⟨o,ho,neg_add_cancel _⟩
  obtain ⟨t,h,ht⟩ := paired_exists hz
  have hc := hs.shifted (-o)
  have h' := dual_simplicial h hc ht
  refine ⟨t,h',⟨_,h.other⟩,?_⟩
  rw [dualH,h_from_f h.symm.nonempty h',h.symm.size]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [h.reverse_f hc.reduced ht (Nat.le_of_lt_succ (mem_range.mp hi)),shift_f]

theorem simple_space (hs : Simple s) (hi : (interior (hull s)).Nonempty) :
    (∀ i ≤ n+1, dualNumber s i = dualNumber s (n+1-i)) ∧
    (∀ i, 1 ≤ i → i < n+1 → dualNumber s 1 ≤ dualNumber s i) ∧
    (n+1 ≤ 5 → ∀ i < (n+1)/2, dualNumber s i ≤ dualNumber s (i+1)) := by
  obtain ⟨t,ht,hi',he⟩ := dual_realization hs hi
  have e (k) : dualNumber s k = h t k := by rw [dualNumber,he,h]
  simp only [e]
  exact ⟨fun _ hk => dehn_sommerville ht hi' hk,fun _ hl hu => middle_bound ht hi' hl hu,
    fun hd _ hk => increasing_through_five ht hi' hd hk⟩

end AlgebraicLifting.PolytopeEuler


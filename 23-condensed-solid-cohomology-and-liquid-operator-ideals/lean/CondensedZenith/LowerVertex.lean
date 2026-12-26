import CondensedZenith.LowerCompression

/-! Finite halfspaces suffice. The price on an unbounded positive polyhedron
is bounded below by its prices at the isolated intersections of tight planes. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedZenith.Anisotropic
open CondensedFrontier.Lower
open CondensedAnalytic.LiquidTheory.Price hiding mass
open Finset
open scoped Classical

structure Plane where
  coeff : Vec
  rhs : ℝ

def pairing (a m : Vec) := ∑ i, a i * m i
def linePoint (m d : Vec) (t : ℝ) : Vec := fun i => m i+t*d i
def feasible (P : Finset Plane) (m : Vec) := ∀ f ∈ P, f.rhs ≤ pairing f.coeff m
def tight (P : Finset Plane) (m : Vec) := P.filter fun f => f.rhs = pairing f.coeff m
def isolated (P : Finset Plane) (m : Vec) :=
  ∀ d : Vec, (∀ f ∈ tight P m, pairing f.coeff d = 0) → d = 0

lemma onLine (a m d : Vec) (t : ℝ) :
    pairing a (linePoint m d t) = pairing a m + t*pairing a d := by
  unfold pairing
  rw [Finset.mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun _ _ => ?_
  unfold linePoint
  ring

lemma reversePairing (a d : Vec) : pairing a (-d) = -pairing a d := by
  simp [pairing,Finset.sum_neg_distrib]

variable {P : Finset Plane} {m d a : Vec}

lemma advancing (hm : feasible P m)
    (hd : ∀ f ∈ tight P m, pairing f.coeff d = 0)
    (h : ∃ f ∈ P, pairing f.coeff d < 0) :
    ∃ t : ℝ, 0 < t ∧ feasible P (linePoint m d t) ∧
      tight P m ⊂ tight P (linePoint m d t) := by
  let Q := P.filter fun f => pairing f.coeff d < 0
  let cost (f : Plane) := (pairing f.coeff m - f.rhs) / (-pairing f.coeff d)
  have hQ : Q.Nonempty := by
    obtain ⟨f,hf,hh⟩ := h
    exact ⟨f,mem_filter.mpr ⟨hf,hh⟩⟩
  obtain ⟨g,hg,hmin⟩ := exists_min_image Q cost hQ
  obtain ⟨hgp,hgd⟩ := mem_filter.mp hg
  have hn : g ∉ tight P m := fun h' => (ne_of_lt hgd) (hd g h')
  have hlo : g.rhs < pairing g.coeff m :=
    lt_of_le_of_ne (hm _ hgp) (fun he => hn (mem_filter.mpr ⟨hgp,he⟩))
  have hp : 0 < cost g := div_pos (sub_pos.mpr hlo) (neg_pos.mpr hgd)
  refine ⟨cost g,hp,?_,?_,?_⟩
  · intro f hf
    rw [onLine]
    rcases lt_or_ge (pairing f.coeff d) 0 with h'|h'
    · have hv := (le_div_iff₀ (neg_pos.mpr h')).mp (hmin f (mem_filter.mpr ⟨hf,h'⟩))
      linarith only [hv]
    exact (hm _ hf).trans (le_add_of_nonneg_right (mul_nonneg hp.le h'))
  · intro f hf
    exact mem_filter.mpr ⟨(mem_filter.mp hf).1, by
      rw [onLine,hd f hf,mul_zero,add_zero]
      exact (mem_filter.mp hf).2⟩
  · intro hs
    apply hn
    apply hs
    refine mem_filter.mpr ⟨hgp,?_⟩
    rw [onLine]
    have he := div_mul_cancel₀ (pairing g.coeff m - g.rhs) (neg_pos.mpr hgd).ne'
    unfold cost
    linarith only [he]

lemma needsPlane (hm : feasible P m)
    (hb : ∀ x, feasible P x → ∀ i, 0 < x i)
    (ha : ∀ i, 0 < a i) (hd : d ≠ 0) (h : pairing a d ≤ 0) :
    ∃ f ∈ P, pairing f.coeff d < 0 := by
  by_contra! bad
  have hlo (i : I) : 0 ≤ d i := by
    by_contra! hi
    let t := m i / (-d i)
    have ht : 0 < t := div_pos (hb _ hm i) (neg_pos.mpr hi)
    have hh : feasible P (linePoint m d t) := by
      intro f hf
      rw [onLine]
      exact (hm f hf).trans (le_add_of_nonneg_right (mul_nonneg ht.le (bad _ hf)))
    have hx := hb _ hh i
    unfold linePoint t at hx
    linarith only [hx,div_mul_cancel₀ (m i) (neg_pos.mpr hi).ne']
  apply hd
  funext i
  have hx : a i * d i ≤ pairing a d :=
    single_le_sum (f := fun j => a j*d j)
      (fun j _ => mul_nonneg (ha j).le (hlo j)) (mem_univ i)
  exact le_antisymm (nonpos_of_mul_nonpos_right (hx.trans h) (ha i)) (hlo i)

/-- No compact truncation of the polyhedron is required. -/
lemma vertexBelow (hm : feasible P m)
    (hb : ∀ x, feasible P x → ∀ i, 0 < x i)
    (ha : ∀ i, 0 < a i) :
    ∃ x, feasible P x ∧ isolated P x ∧ pairing a x ≤ pairing a m := by
  let S := P.powerset.filter fun A => ∃ x, feasible P x ∧ pairing a x ≤ pairing a m ∧
    A = tight P x
  have mem {x} (hx : feasible P x) (hy : pairing a x ≤ pairing a m) : tight P x ∈ S :=
    mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),x,hx,hy,rfl⟩
  obtain ⟨A,hA,hmax⟩ := exists_max_image S Finset.card ⟨_,mem hm le_rfl⟩
  obtain ⟨x,hx,hy,rfl⟩ := (mem_filter.mp hA).2
  refine ⟨x,hx,?_,hy⟩
  have rules (u : Vec) (hu : ∀ f ∈ tight P x, pairing f.coeff u = 0)
      (hne : u ≠ 0) (hl : pairing a u ≤ 0) : False := by
    obtain ⟨t,ht,ht',hs⟩ := advancing hx hu (needsPlane hx hb ha hne hl)
    have hq : pairing a (linePoint x u t) ≤ pairing a m := by
      rw [onLine]
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le hl)).trans hy
    exact (not_lt.mpr (hmax _ (mem ht' hq))) (card_lt_card hs)
  intro u hu
  by_contra hne
  rcases le_total (pairing a u) 0 with h|h
  · exact rules u hu hne h
  exact rules (-u) (fun f hf => by rw [reversePairing,hu f hf,neg_zero]) (neg_ne_zero.mpr hne)
    (by rw [reversePairing]; exact neg_nonpos.mpr h)

theorem vertexPrice {T : ℝ} (hm : feasible P m)
    (hb : ∀ x, feasible P x → ∀ i, 0 < x i)
    (hu : ∀ x, feasible P x → isolated P x → T ≤ ∑ i, root (x i)) :
    T ≤ ∑ i, root (m i) := by
  let a (i : I) := slope (m i)
  have ha (i : I) : 0 < a i := by
    have hp := root_pos (hb _ hm i)
    unfold a CondensedFrontier.Lower.slope
    positivity
  obtain ⟨x,hx,hv,hy⟩ := vertexBelow hm hb ha
  have point (i : I) : root (x i) ≤ root (m i) + (a i * x i - a i * m i) := by
    have h := support (hb _ hm i) (root_nn (hb _ hx i).le)
    rw [root_cube (hb _ hx i).le,mul_sub] at h
    exact h
  have hsum := sum_le_sum (s := univ) (fun i _ => point i)
  rw [sum_add_distrib,sum_sub_distrib] at hsum
  exact (hu _ hx hv).trans (hsum.trans (add_le_of_nonpos_right (sub_nonpos.mpr hy)))

end CondensedZenith.Anisotropic

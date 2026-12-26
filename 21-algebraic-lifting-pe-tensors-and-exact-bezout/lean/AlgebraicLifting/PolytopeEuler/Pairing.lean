import AlgebraicLifting.PolytopeEuler.TopProduct

/-! Opposite-shell monomials give a triangular matrix, so straightening
gives the exact Hilbert function of the volume algebra. -/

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

variable {I : Finset (Idx d)}

theorem slot_zero (hI : I ⊆ slots d) : 0 ∉ I := fun h => ((slots_mem _).mp (hI h)) rfl

theorem ordered {T : Finset (Row s)} (he : I.card = T.card) :
    I.image (orderWord I T he) = T := by
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    unfold orderWord; rw [dite_eq_left hj]
    exact (equivOfCardEq he ⟨j,hj⟩).property
  intro hi
  obtain ⟨j,hj⟩ := (equivOfCardEq he).surjective ⟨i,hi⟩
  exact mem_image.mpr ⟨j.val,j.property,by unfold orderWord; rw [dite_eq_left j.property,hj]⟩

theorem upper_vertex (g : Direction B q) {z : V d} (hx : x ∈ B.roof)
    (hz : z ∈ B.roof)
    (h : ∀ i ∈ outer B x \ B.negative q x, i ∈ active B.D.L B.h z)
    (hc : some none ∈ active B.D.L B.h z) (hne : z ≠ x) : q x < q z := by
  have ht : B.transverse (-q) := fun x' hx' i hi => neg_ne_zero.mpr (g.trans x' hx' i hi)
  have h' : ∀ i ∈ B.negative (-q) x, i ∈ active B.D.L B.h z := by
    intro i hi
    by_cases he : i = some none
    · exact he.symm ▸ hc
    obtain ⟨ha,ha'⟩ := (B.negative_iff _ _ _).mp hi
    have h₀ : i ≠ none := fun e => ((B.mem_roof _).mp hx).2 (e ▸ ha)
    refine h _ (mem_sdiff.mpr ⟨mem_outer.mpr ⟨h₀,he,ha⟩,fun h' => ?_⟩)
    exact (neg_lt_zero.mp ha').not_gt ((B.negative_iff _ _ _).mp h').2
  exact neg_lt_neg_iff.mp (lower_vertex ht hx ((B.mem_roof _).mp hz).1.1 h' hne)

theorem complementary_test (c : Context s o) (g : Direction B q) (hI : I ⊆ slots d)
    (y : B.layer q I.card) :
    ∃ b : Word d (Index s), b 0 = some none ∧
      (slots d \ I).image b = outer B y \ B.negative q y := by
  obtain ⟨hy,hk⟩ := mem_filter.mp y.property
  have he : (slots d \ I).card = (outer B y \ B.negative q y).card := by
    rw [card_sdiff_of_subset hI,card_sdiff_of_subset (g.subset hy),c.outer_card hy,hk,slots_card]
  let b := orderWord (slots d \ I) (outer B y \ B.negative q y) he
  refine ⟨update b 0 (some none),update_self _ _ _,?_⟩
  refine (image_congr ?_).trans (ordered he)
  intro j hj
  exact update_of_ne ((slots_mem _).mp (mem_sdiff.mp hj).1) _ _

theorem test_triangular (c : Context s o) (g : Direction B q) (hI : I ⊆ slots d)
    (p : ChamberPolar B.D) (y : B.layer q I.card) :
    ∃ W : B.Test, standardRow p I q y W ≠ 0 ∧
      ∀ x : B.layer q I.card, x ≠ y → standardRow p I q x W ≠ 0 → q y.val < q x.val := by
  obtain ⟨b,hb,him⟩ := complementary_test c g hI y
  let W : B.Test := ⟨atoms b,none,B.centre_mem,by rw [atoms,hb]⟩
  let a (x : B.layer q I.card) :=
    orderWord I (B.negative q x) (mem_filter.mp x.property).2.symm
  let v (x) := I.piecewise (a x) b
  have hv (x) : standardRow p I q x W = p.T (atoms (v x)) := by
    unfold standardRow entry
    apply congrArg p.T
    funext i
    change I.piecewise (atoms (a x)) (atoms b) i = atom (I.piecewise (a x) b i)
    by_cases h : i ∈ I
    · rw [piecewise_eq_of_mem _ _ _ h,piecewise_eq_of_mem _ _ _ h]
      rfl
    rw [piecewise_eq_of_notMem _ _ _ h,piecewise_eq_of_notMem _ _ _ h]
    rfl
  have hv₀ (x) : v x 0 = some none := by
    unfold v
    rw [piecewise_eq_of_notMem _ _ _ (slot_zero hI),hb]
  have hv₁ (x) : I.image (v x) = B.negative q x := by
    refine (image_congr ?_).trans (ordered (mem_filter.mp x.property).2.symm)
    intro j hj
    exact piecewise_eq_of_mem _ _ _ hj
  have hv₂ (x) : (slots d \ I).image (v x) = outer B y \ B.negative q y := by
    refine (image_congr ?_).trans him
    intro j hj
    exact piecewise_eq_of_notMem _ _ _ (mem_sdiff.mp hj).2
  obtain ⟨hy,_⟩ := mem_filter.mp y.property
  refine ⟨W,?_,?_⟩
  · rw [hv]
    refine top_nonzero c p hy _ (hv₀ y) ?_
    calc
      _ = (I ∪ (slots d \ I)).image (v y) := by rw [union_sdiff_of_subset hI]
      _ = _ := by rw [image_union,hv₁,hv₂,union_sdiff_of_subset (g.subset hy)]
  intro x hne h
  rw [hv] at h
  obtain ⟨z,hz,hz'⟩ := p.support _ B.mem (v x) h
  have hc : some none ∈ active B.D.L B.h z := hv₀ x ▸ hz' 0
  have hz₀ : z ∈ B.roof := (B.mem_roof z).mpr ⟨hz,
    fun e => B.separate none B.centre_mem ⟨z,hz.1,hc,e⟩⟩
  obtain ⟨hx,_⟩ := mem_filter.mp x.property
  have hx' : ∀ i ∈ B.negative q x, i ∈ active B.D.L B.h z := by
    rw [← hv₁]
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact hz' j
  have hy' : ∀ i ∈ outer B y \ B.negative q y, i ∈ active B.D.L B.h z := by
    rw [← hv₂ x]
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact hz' j
  by_cases hz₁ : z = x.val
  · exact (upper_vertex g hy hz₀ hy' hc
      (fun e => hne (Subtype.ext (hz₁.symm.trans e)))).trans_eq (congrArg q hz₁)
  have he := lower_vertex g.trans hx hz.1 hx' hz₁
  by_cases hz₂ : z = y.val
  · rwa [hz₂] at he
  exact (upper_vertex g hy hz₀ hy' hc hz₂).trans he

theorem rows_independent (c : Context s o) (g : Direction B q) (hI : I ⊆ slots d)
    (p : ChamberPolar B.D) : LinearIndependent ℝ (standardRow (B := B) p I q) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf z
  by_contra hn
  obtain ⟨y,hy,hm⟩ := exists_max_image (univ.filter fun x => f x ≠ 0) (fun x => q x.val)
    ⟨z,mem_filter.mpr ⟨mem_univ _,hn⟩⟩
  obtain ⟨W,hd,ht⟩ := test_triangular c g hI p y
  have he := congrFun hf W
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at he
  have hz' (x) (hx : x ∈ univ) (hne : x ≠ y) :
      f x * standardRow p I q x W = 0 := by
    by_contra hn'
    obtain ⟨hx',hx''⟩ := mul_ne_zero_iff.mp hn'
    exact (hm x (mem_filter.mpr ⟨hx,hx'⟩)).not_gt (ht x hne hx'')
  rw [sum_eq_single_of_mem y (mem_univ _) hz'] at he
  exact mul_ne_zero (mem_filter.mp hy).2 hd he

theorem hilbert_function (c : Context s o) (g : Direction B q) (hI : I ⊆ slots d)
    (p : ChamberPolar B.D) :
    (finrank ℝ (rowSpace (B := B) p I q) : ℤ) = h s I.card := by
  unfold rowSpace
  rw [shell_coeff c g,finrank_span_eq_card (rows_independent c g hI p),Fintype.card_coe]

end Star
end AlgebraicLifting.PolytopeEuler


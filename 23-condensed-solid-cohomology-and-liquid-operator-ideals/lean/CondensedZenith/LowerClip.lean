import CondensedZenith.LowerEdge

/-! Exact halfspace intersection and active rows, also at nonsimple vertices. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedZenith.Anisotropic
open CondensedFrontier.Lower
open Finset
open scoped Classical

variable {P : Finset Plane} {p : Plane} {x y z d : Vec}

lemma pairingCross (a : Vec) (p : Plane) (x y : Vec) :
    pairing a (crossingPoint p x y) =
      (slack p x * pairing a y - slack p y * pairing a x) / (slack p x - slack p y) := by
  simp only [pairing,crossingPoint,mul_sum,← sum_sub_distrib,Finset.sum_div]
  exact sum_congr rfl fun _ _ => by ring

lemma slackCross (f : Plane) (h : slack p y < slack p x) :
    slack f (crossingPoint p x y) =
      (slack p x * slack f y - slack p y * slack f x) / (slack p x - slack p y) := by
  have hn := (sub_pos.mpr h).ne'
  rw [slack,pairingCross]
  rw [eq_div_iff hn,sub_mul,div_mul_cancel₀ _ hn]
  unfold slack
  ring

lemma crossPlane (h : slack p y < slack p x) :
    slack p (crossingPoint p x y) = 0 := by
  rw [slackCross p h,mul_comm,sub_self,zero_div]

lemma crossFeasible (hx : feasible P x) (hy : feasible P y) (hp : 0 < slack p x)
    (hn : slack p y < 0) : feasible (insert p P) (crossingPoint p x y) := by
  rw [feasibleInsert,crossPlane (hn.trans hp)]
  refine ⟨?_,le_rfl⟩
  intro f hf
  rw [← sub_nonneg]
  change 0 ≤ slack f _
  rw [slackCross f (hn.trans hp)]
  exact div_nonneg (sub_nonneg.mpr
    ((mul_nonpos_of_nonpos_of_nonneg hn.le (sub_nonneg.mpr (hx _ hf))).trans
    (mul_nonneg hp.le (sub_nonneg.mpr (hy _ hf))))) (sub_pos.mpr (hn.trans hp)).le

lemma crossTight (hx : feasible P x) (hy : feasible P y) (hp : 0 < slack p x)
    (hn : slack p y < 0) :
    tight P (crossingPoint p x y) = tight P x ∩ tight P y := by
  ext f
  rw [mem_inter,tightMember,tightMember,tightMember,slackCross f (hn.trans hp),
    div_eq_zero_iff,or_iff_left (sub_pos.mpr (hn.trans hp)).ne',sub_eq_zero]
  constructor
  · rintro ⟨hf,he⟩
    have ho := mul_nonneg hp.le (show 0 ≤ slack f y from sub_nonneg.mpr (hy _ hf))
    have hl := mul_nonpos_of_nonpos_of_nonneg hn.le
      (show 0 ≤ slack f x from sub_nonneg.mpr (hx _ hf))
    have he' := le_antisymm (he.le.trans hl) ho
    exact ⟨⟨hf,(mul_eq_zero.mp (he.symm.trans he')).resolve_left hn.ne⟩,
      ⟨hf,(mul_eq_zero.mp he').resolve_left hp.ne'⟩⟩
  rintro ⟨⟨hf,he⟩,_,he'⟩
  exact ⟨hf,by rw [he,he',mul_zero,mul_zero]⟩

lemma insertTight (P : Finset Plane) (p : Plane) (x : Vec) :
    tight (insert p P) x =
    if slack p x = 0 then insert p (tight P x) else tight P x := by
  split <;> ext f <;> simp only [tightMember,mem_insert] <;> grind

theorem incidence (hx : feasible P x) (hy : feasible P y) (hp : 0 < slack p x)
    (hn : slack p y < 0) :
    tight (insert p P) (crossingPoint p x y) = insert p (tight P x ∩ tight P y) := by
  rw [insertTight,ite_eq_left (crossPlane (hn.trans hp)),crossTight hx hy hp hn]

lemma fixedValue {a : Vec} (h : noEscape P) (hv : feasible P z)
    (ha : ∀ w, vertex P w → tight P z ⊆ tight P w → pairing a w = pairing a z)
    (hd : nullDir P z d) : pairing a d = 0 := by
  have hh (u : Vec) (hu : nullDir P z u) : pairing a u ≤ 0 := by
    by_contra! hp
    have hn : u ≠ 0 := by
      intro e
      simp [e,pairing] at hp
    obtain ⟨t,ht,hf,hs⟩ := advancing hv hu (h u hn)
    obtain ⟨w,hw,hw',he⟩ := faceMaximum h hf a
    rw [onLine,ha w hw (hs.1.trans hw')] at he
    exact (not_le.mpr (lt_add_of_pos_right (pairing a z) (mul_pos ht hp))) he
  have hn := hh (-d) (memNull hd)
  rw [reversePairing,neg_nonpos] at hn
  exact le_antisymm (hh d hd) hn

lemma endpointFunctional (p : Plane) (i : I) (c : ℝ) (u : Vec) :
    pairing (fun j => (if j = i then 1 else 0) - c*p.coeff j) u =
      u i - c * pairing p.coeff u := by
  simp [pairing,sub_mul,sum_sub_distrib,ite_mul,mul_sum,mul_assoc]

theorem cutEdge (h : noEscape P) (hx : vertex P x) (hy : vertex P y) (hl : linked P x y)
    (hp : 0 < slack p x) (hn : slack p y < 0) :
    vertex (insert p P) (crossingPoint p x y) := by
  have hv := crossFeasible hx.1 hy.1 hp hn
  refine ⟨hv,?_⟩
  intro d hd
  obtain ⟨hu,hd'⟩ := nullInsert (show nullDir _ _ d from hd)
  specialize hd' (crossPlane (hn.trans hp))
  funext i
  let c := (x i-y i)/(slack p x-slack p y)
  let a : Vec := fun j => (if j = i then 1 else 0) - c*p.coeff j
  have hn' := (sub_pos.mpr (hn.trans hp)).ne'
  have he : pairing a x = pairing a y := by
    dsimp only [a]
    rw [endpointFunctional,endpointFunctional]
    have ee : c * (slack p x-slack p y) = x i - y i := div_mul_cancel₀ _ hn'
    unfold slack at ee
    linarith only [ee]
  have ez : pairing a (crossingPoint p x y) = pairing a y := by
    rw [pairingCross,he,div_eq_iff hn']
    ring
  have ha (w : Vec) (hw : vertex P w)
      (hs : tight P (crossingPoint p x y) ⊆ tight P w) :
      pairing a w = pairing a (crossingPoint p x y) := by
    rw [crossTight hx.1 hy.1 hp hn] at hs
    rcases hl.2 w hw hs with rfl|rfl <;> rw [ez]
    exact he
  have eq := fixedValue h (feasibleInsert.mp hv).1 ha hu
  dsimp only [a] at eq
  rw [endpointFunctional,hd',mul_zero,sub_zero] at eq
  exact eq

/-- All and only the points retained by clipping are vertices. -/
theorem clipped (h : noEscape P) :
    vertex (insert p P) z ↔ (vertex P z ∧ 0 ≤ slack p z) ∨
      ∃ x y, vertex P x ∧ vertex P y ∧ linked P x y ∧ 0 < slack p x ∧ slack p y < 0 ∧
        z = crossingPoint p x y := by
  constructor
  · intro hv
    by_cases hn : isolated P z
    · obtain ⟨hf,hs⟩ := feasibleInsert.mp hv.1
      exact Or.inl ⟨⟨hf,hn⟩,hs⟩
    exact Or.inr (newVertex h hv hn)
  rintro (⟨hv,hs⟩|⟨x,y,hx,hy,hl,hp,hn,rfl⟩)
  · refine ⟨feasibleInsert.mpr ⟨hv.1,hs⟩,?_⟩
    intro d hd
    exact hv.2 d (nullInsert (show nullDir (insert p P) z d from hd)).1
  exact cutEdge h hx hy hl hp hn

end CondensedZenith.Anisotropic

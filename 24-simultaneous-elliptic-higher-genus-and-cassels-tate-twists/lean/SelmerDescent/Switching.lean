import SelmerDescent.Weil
import SelmerDescent.Parity
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.Switching
open Module LinearMap
abbrev V := Vec 2
variable {U : Type} [AddCommGroup U] [Module F U]
abbrev Maps (U : Type) [AddCommGroup U] [Module F U] := U →ₗ[F] V

def det (v w : V) := v 0 * w 1 + v 1 * w 0
def OnLine (v w : V) : Prop := w = 0 ∨ w = v
def Collinear (S : Submodule F (Maps U)) : Prop :=
  ∃ v : V, v ≠ 0 ∧ ∀ f ∈ S, ∀ x, OnLine v (f x)

lemma det_zero (v w : V) : det v w = 0 ↔ v = 0 ∨ w = 0 ∨ w = v := by
  revert v w
  decide

lemma mixed (v w a : V) (hv : v ≠ 0) (ha : a ≠ 0)
    (h : det w a = 0) (h' : det (v+w) a = 0) : v = a := by
  rw [det_zero] at h h'
  rcases h with h|h|h
  · rw [h, add_zero] at h'
    exact (h'.resolve_left hv |>.resolve_left ha).symm
  · exact (ha h).elim
  · subst w
    rcases h' with h'|h'|h'
    · exact (eq_neg_of_add_eq_zero_left h').trans (CharTwo.neg_eq _)
    · exact (ha h').elim
    · exact (hv (add_right_cancel (h'.symm.trans (zero_add a).symm))).elim

lemma line_aux (f g : Maps U) (hg : g ≠ 0) (hd : ∀ x, det (f x) (g x) = 0)
    (x : U) (hx : f x ≠ 0) (hx' : g x = 0) :
    ∀ y, OnLine (f x) (f y) ∧ OnLine (f x) (g y) := by
  have step (s t : U) (hs : f s ≠ 0) (hs' : g s = 0) (ht : g t ≠ 0) : f s = g t := by
    apply mixed _ (f t) _ hs ht (hd t)
    simpa only [map_add, hs', zero_add] using hd (s+t)
  obtain ⟨t,ht⟩ : ∃ t, g t ≠ 0 := by
    by_contra! h
    exact hg (LinearMap.ext h)
  intro y
  by_cases hy : g y = 0
  · refine ⟨?_, Or.inl hy⟩
    by_cases hf : f y = 0
    · exact .inl hf
    exact .inr ((step y t hf hy ht).trans (step x t hx hx' ht).symm)
  · have e := step x y hx hx' hy
    exact ⟨((det_zero _ _).mp (hd y)).imp_right
      (fun h => (h.resolve_left hy).symm.trans e.symm), Or.inr e.symm⟩

lemma on_add {v a b : V} (ha : OnLine v a) (hb : OnLine v b) : OnLine v (a+b) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    simp [OnLine, CharTwo.add_self_eq_zero]

/-- Over the two-element field independence is nonzero and distinct. -/
theorem diagonal_iff (f g : Maps U) (hf : f ≠ 0) (hg : g ≠ 0) (hne : f ≠ g) :
    (∀ x, det (f x) (g x) = 0) ↔
    ∃ v : V, v ≠ 0 ∧ ∀ x, OnLine v (f x) ∧ OnLine v (g x) := by
  constructor
  · intro hd
    obtain ⟨x,hx⟩ : ∃ x, f x ≠ 0 := by
      by_contra! h
      exact hf (LinearMap.ext h)
    refine ⟨f x,hx,?_⟩
    rcases ((det_zero _ _).mp (hd x)).resolve_left hx with h|h
    · exact line_aux f g hg hd x hx h
    have hd' (y : U) : det (f y) ((f + g) y) = 0 := by
      rw [LinearMap.add_apply]
      rcases (det_zero _ _).mp (hd y) with e|e|e <;>
        simp [det_zero,e,CharTwo.add_self_eq_zero]
    have hfg : f + g ≠ 0 := fun e => hne
      (LinearMap.ext fun z => (eq_neg_of_add_eq_zero_left
        (show f z + g z = 0 from DFunLike.congr_fun e z)).trans (CharTwo.neg_eq _))
    intro y
    obtain ⟨a,b⟩ := line_aux f (f + g) hfg hd' x hx
      (by rw [LinearMap.add_apply,h,CharTwo.add_self_eq_zero]) y
    refine ⟨a,?_⟩
    simpa only [LinearMap.add_apply, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      using on_add a b
  · rintro ⟨v,_,h⟩ x
    rw [det_zero]
    obtain ⟨a,b⟩ := h x
    exact a.elim Or.inl fun e => Or.inr (b.imp_right fun d => d.trans e.symm)

variable [FiniteDimensional F U]
local notation "Space" => Submodule F (Maps U)

omit [FiniteDimensional F U] in
theorem glue_lines (P Q : Space) (hp : Collinear P) (hq : Collinear Q)
    (h : P ⊓ Q ≠ ⊥) : Collinear (P ⊔ Q) := by
  obtain ⟨f,hf,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨x,hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! e
    exact hne (LinearMap.ext e)
  obtain ⟨v,hv,p⟩ := hp
  obtain ⟨w,_,q⟩ := hq
  have eq := ((p f hf.1 x).resolve_left hx).symm.trans ((q f hf.2 x).resolve_left hx)
  subst w
  refine ⟨v,hv,?_⟩
  intro g hg y
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hg
  exact on_add (p a ha y) (q b hb y)

/-- Each non-common vector can be removed by a single switch of a binary local
condition. All other vectors in the hyperplane survive that switch. -/
theorem switching (family : Set Space) (C : Space) (hc : finrank F C ≤ 1)
    (switch : ∀ S ∈ family, ∀ f ∈ S, f ∉ C →
      ∃ T ∈ family, T ≤ S ∧ f ∉ T ∧ finrank F S = finrank F T + 1)
    (planes : ∀ S ∈ family, finrank F S = 2 → Collinear S)
    (S : Space) (hs : S ∈ family) (hd : 2 ≤ finrank F S) : Collinear S := by
  by_cases he : finrank F S = 2
  · exact planes S hs he
  have pick (P : Space) (hp : P ≤ S) (n : 2 ≤ finrank F P) :
      ∃ f ∈ P, f ∉ C := by
    by_contra! h
    have hle : P ≤ C := fun f hf => h f hf
    exact (by have := Submodule.finrank_mono hle; omega : False)
  obtain ⟨f,hf,hf'⟩ := pick S le_rfl hd
  obtain ⟨P,hp,hps,_,np⟩ := switch S hs f hf hf'
  obtain ⟨g,hg,hg'⟩ := pick P hps (by omega)
  obtain ⟨Q,hq,hqs,hgq,nq⟩ := switch S hs g (hps hg) hg'
  have hlt : Q < P ⊔ Q := lt_of_le_not_ge le_sup_right
    (fun h => hgq (h ((show P ≤ P ⊔ Q from le_sup_left) hg)))
  have hsum : P ⊔ Q = S := by
    have h := sup_le hps hqs
    have h₁ := Submodule.finrank_lt_finrank_of_lt hlt
    have h₂ := Submodule.finrank_mono h
    exact Submodule.eq_of_le_of_finrank_eq h (by omega)
  have meet : P ⊓ Q ≠ ⊥ := by
    intro e
    have h := Submodule.finrank_sup_add_finrank_inf_eq P Q
    rw [e, hsum, finrank_bot] at h
    omega
  have cp := switching family C hc switch planes P hp (by omega)
  have cq := switching family C hc switch planes Q hq (by omega)
  exact hsum ▸ glue_lines P Q cp cq meet
termination_by finrank F S
decreasing_by all_goals omega


/-- Single-place cut condition with no dimension postulate. -/
theorem switch_by_functionals {I : Type} (family : Set Space) (C : Space) (hc : finrank F C ≤ 1)
    (l : I → (Maps U →ₗ[F] F))
    (common : ∀ S ∈ family, ∀ x ∈ S, (∀ i, l i x = 0) → x ∈ C)
    (cut : ∀ S ∈ family, ∀ i, ¬ S ≤ ker (l i) → S ⊓ ker (l i) ∈ family)
    (planes : ∀ S ∈ family, finrank F S = 2 → Collinear S)
    (S : Space) (hs : S ∈ family) (hd : 2 ≤ finrank F S) : Collinear S := by
  apply switching family C hc _ planes S hs hd
  intro T ht f hf hne
  obtain ⟨i,hi⟩ : ∃ i, l i f ≠ 0 := by
    by_contra! h
    exact hne (common T ht f hf h)
  have h : ¬ T ≤ ker (l i) := fun e => hi (e hf)
  exact ⟨_,cut T ht i h,inf_le_left, fun e => hi e.2, (Parity.hyperplane T (l i) h).symm⟩

end SelmerDescent.Switching

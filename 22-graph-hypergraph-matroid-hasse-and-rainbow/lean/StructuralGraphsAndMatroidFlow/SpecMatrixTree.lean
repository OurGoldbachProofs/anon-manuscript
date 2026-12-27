module

public import StructuralGraphsAndMatroidFlow.SpecCauchyBinet
public import StructuralGraphsAndMatroidFlow.FlowIncidence

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Matrix SimpleGraph
namespace StructuralGraphsAndMatroidFlow
namespace Spectral

open Finset

variable {V E : Type*}

/-- Connectivity by cuts. Every nonempty set of vertices closed under the selected
undirected edges contains every vertex. Edges have labels, so repetitions count. -/
def joins (s t : E → V) (T : Finset E) : Prop :=
  ∀ U : Set V, (∀ e ∈ T, s e ∈ U ↔ t e ∈ U) → ∀ x y : V, x ∈ U → y ∈ U

lemma joins_iff_const {s t : E → V} {T : Finset E} (r : V) :
    joins s t T ↔ ∀ f : V → ℤ, f r = 0 → (∀ e ∈ T, f (s e) = f (t e)) → f = 0 := by
  classical
  constructor
  · intro h f hf he
    funext x
    exact h {y | f y = 0} (fun e hmem => by simp [he e hmem]) r x hf
  · intro h U hU x y hx
    let p (v : V) : ℤ := if v ∈ U then 1 else 0
    have hc := h (fun v => p v - p r) (sub_self _)
      (fun e ht => by simp [p, hU e ht])
    have hxy : p x - p r = p y - p r := (congrFun hc x).trans (congrFun hc y).symm
    have := sub_left_inj.mp hxy
    by_contra hy
    simp [p, hx, hy] at this

variable [Fintype V] [DecidableEq V]

def reducedInc (s t : E → V) (r : V) :=
  (directedInc s t).submatrix (Subtype.val : {v // v ≠ r} → V) id

lemma puncturedCard (r : V) :
    Fintype.card {v // v ≠ r} = Fintype.card V - 1 := by
  rw [Fintype.card_subtype_compl (fun v => v = r)]
  simp

lemma pinValue (r : V) (f : V → ℤ) (hf : f r = 0) (x : V) :
    (∑ i : {v // v ≠ r}, f i * (if (i : V) = x then 1 else 0)) = f x := by
  by_cases he : x = r
  · subst x
    rw [hf]
    exact Finset.sum_eq_zero fun i _ => by simp [i.property]
  · rw [Fintype.sum_eq_single (⟨x, he⟩ : {v // v ≠ r})]
    · simp
    · intro i hi
      have h : (i : V) ≠ x := fun e => hi (Subtype.ext e)
      simp [h]

lemma reducedApply (s t : E → V) (r : V) (f : V → ℤ) (hf : f r = 0)
    {T : Finset E} (a : {v // v ≠ r} ≃ T) (j : {v // v ≠ r}) :
    ((fun i : {v // v ≠ r} => f i) ᵥ*
      (reducedInc s t r).submatrix id (Subtype.val ∘ a)) j =
      f (s (a j)) - f (t (a j)) := by
  simp only [Matrix.vecMul, dotProduct, reducedInc, directedInc, Matrix.submatrix_apply,
    id_eq, Function.comp_apply, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib, pinValue r f hf]

theorem reducedNonzero (s t : E → V) (r : V) {T : Finset E} (a : {v // v ≠ r} ≃ T) :
    ((reducedInc s t r).submatrix id (Subtype.val ∘ a)).det ≠ 0 ↔ joins s t T := by
  rw [← Matrix.separatingLeft_iff_det_ne_zero, Matrix.separatingLeft_iff_forall_vecMul_eq_zero,
    joins_iff_const r]
  constructor
  · intro h f hf he
    have hk := h (fun i => f i) (by
      funext j
      rw [reducedApply s t r f hf a j, he _ (a j).property, sub_self]
      rfl)
    funext x
    by_cases hx : x = r
    · exact hx.symm ▸ hf
    · exact congrFun hk ⟨x, hx⟩
  · intro h w hw
    let f (x : V) := if hx : x ≠ r then w ⟨x, hx⟩ else 0
    have hf : f r = 0 := by simp [f]
    have he : (fun i : {v // v ≠ r} => f i) = w := by
      funext i
      simp [f, i.property]
    have hh : f = 0 := by
      apply h f hf
      intro u hu
      obtain ⟨j, hj⟩ := a.surjective ⟨u, hu⟩
      have hj' := reducedApply s t r f hf a j
      rw [he, hw, hj] at hj'
      exact sub_eq_zero.mp hj'.symm
    rw [← he, hh]
    rfl

variable [Fintype E]

/-- Undirected graph Laplacian with one incidence column per edge label. -/
def lap (s t : E → V) : Matrix V V ℤ := directedInc s t * (directedInc s t)ᵀ

def cofactor (L : Matrix V V ℤ) (r : V) : ℤ :=
  (L.submatrix (Subtype.val : {v // v ≠ r} → V) (Subtype.val : {v // v ≠ r} → V)).det

open scoped Classical in
noncomputable def trees (s t : E → V) : Finset (Finset E) :=
  ((Finset.univ : Finset E).powersetCard (Fintype.card V - 1)).filter (joins s t)

omit [Fintype E] in
lemma gramIndicator [DecidableEq E] (s t : E → V) (r : V) (T : Finset E)
    (h : T.card = Fintype.card V - 1) [Decidable (joins s t T)] :
    (((reducedInc s t r)ᵀ * reducedInc s t r).submatrix
      (Subtype.val : T → E) (Subtype.val : T → E)).det =
      if joins s t T then 1 else 0 := by
  classical
  let a : {v // v ≠ r} ≃ T := Fintype.equivOfCardEq (by
    rw [puncturedCard, Fintype.card_coe, h])
  rw [gramTerm _ T a]
  have hn := reducedNonzero s t r a
  have hu := (directedTU s t).submatrix (Subtype.val : {v // v ≠ r} → V) id
  obtain ⟨v, hv⟩ := (Matrix.isTotallyUnimodular_iff_fintype (reducedInc s t r)).mp hu
    _ id (Subtype.val ∘ a)
  rw [← hv] at hn ⊢
  split
  · rename_i ht
    have := hn.mpr ht
    cases v <;> norm_num
    exact this rfl
  · rename_i ht
    rw [not_ne_iff.mp (mt hn.mp ht)]
    norm_num

/-- Kirchhoff's matrix-tree formula for finite undirected multigraphs, including
disconnected graphs, with loops making a zero contribution. -/
theorem kirchhoff (s t : E → V) (r : V) :
    cofactor (lap s t) r = ((trees s t).card : ℤ) := by
  classical
  have heq : cofactor (lap s t) r = (reducedInc s t r * (reducedInc s t r)ᵀ).det := by
    unfold cofactor lap
    rw [Matrix.submatrix_mul _ _ _ (id : E → E) _ Function.bijective_id]
    rfl
  rw [heq, cauchyBinet, puncturedCard]
  calc
    _ = ∑ T ∈ (Finset.univ : Finset E).powersetCard (Fintype.card V - 1),
        if joins s t T then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun T hT => gramIndicator s t r T ?_
      exact (Finset.mem_powersetCard.mp hT).2
    _ = _ := by rw [← Finset.sum_filter]; simp [trees]

end Spectral
end StructuralGraphsAndMatroidFlow

import QuadraticFormsAndSpinorGenera.DescentPeel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Multivariable representation by iteration of the one-variable theorem. -/

namespace QuadraticFormsAndSpinorGenera
namespace Cassels

open Polynomial
open scoped nonZeroDivisors

universe u

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {F K : Type u} [Field F] [Field K]
variable {a : ι → F} {b : κ → F} {U : Set (ι → F)} {c : F} {s : Finset κ}

def Frame (a : ι → F) (b : κ → F) (U : Set (ι → F)) (c : F) (s : Finset κ) : Prop :=
  ∃ y : κ → ι → F, ∀ i ∈ s, diag a (y i) = c * b i ∧ Orth a U (y i) ∧
    ∀ j ∈ s, i ≠ j → pair a (y i) (y j) = 0

omit [Fintype κ] in
theorem frame_insert [DecidableEq κ] {i : κ} {t : ι → F}
    (ht : diag a t = c * b i) (hot : Orth a U t)
    (h : Frame a b (insert t U) c s) : Frame a b U c (insert i s) := by
  obtain ⟨y, hy⟩ := h
  refine ⟨Function.update y i t, ?_⟩
  intro j hj
  by_cases he : j = i
  · subst j
    rw [Function.update_self]
    refine ⟨ht,hot,?_⟩
    intro k hk hne
    rw [Function.update_of_ne hne.symm]
    exact (hy k ((Finset.mem_insert.mp hk).resolve_left hne.symm)).2.1 _ (Set.mem_insert t _)
  have hm := (Finset.mem_insert.mp hj).resolve_left he
  rw [Function.update_of_ne he]
  refine ⟨(hy j hm).1, fun u hu => (hy j hm).2.1 u (Set.mem_insert_of_mem t hu), ?_⟩
  intro k hk hne
  by_cases hki : k = i
  · subst k
    rw [Function.update_self,pair_comm]
    exact (hy j hm).2.1 _ (Set.mem_insert t _)
  rw [Function.update_of_ne hki]
  exact (hy j hm).2.2 k ((Finset.mem_insert.mp hk).resolve_left hki) hne

theorem diag_update [DecidableEq κ] (b x : κ → F) (i : κ) (h : x i = 0) (r : F) :
    diag b (Function.update x i r) = diag b x + b i * r^2 := by
  unfold diag
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun j => b j * x j ^ 2) (Finset.mem_univ i),
    Function.update_self,h]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

omit [Fintype ι] in
theorem extSet_insert (e : F →+* K) (t : ι → F) :
    extSet e (insert t U) = insert (e ∘ t) (extSet e U) := Set.image_insert_eq

omit [Fintype ι] in
theorem extSet_comp {L : Type u} [Field L] (f : K →+* L) (e : F →+* K) :
    extSet (f.comp e) U = extSet f (extSet e U) := by
  unfold extSet
  rw [Set.image_image]
  rfl

theorem orth_map (e : F →+* K) {x : ι → F} (h : Orth a U x) :
    Orth (e ∘ a) (extSet e U) (e ∘ x) := by
  rintro _ ⟨u,hu,rfl⟩
  rw [← map_pair, h _ hu, map_zero]

/-- The last two clauses descend both constant values and the generic value of
the selected subform. The first descent lets us choose a normal over the base. -/
structure Generic (a : ι → F) (b : κ → F) (s : Finset κ) (e : F →+* K) (t : κ → K) : Prop where
  left : Anis (e ∘ a)
  right : Anis (e ∘ b)
  nz : ∀ i, t i ≠ 0 ↔ i ∈ s
  const : ∀ (U : Set (ι → F)) (c : F) (x : ι → K),
    diag (e ∘ a) x = e c → Orth (e ∘ a) (extSet e U) x →
      ∃ v, diag a v = c ∧ Orth a U v
  frame : ∀ (U : Set (ι → F)) (c : F) (x : ι → K),
    diag (e ∘ a) x = e c * diag (e ∘ b) t → Orth (e ∘ a) (extSet e U) x →
      Frame a b U c s

theorem ne_two_map [NeZero (2 : F)] (e : F →+* K) : NeZero (2 : K) := by
  refine ⟨?_⟩
  simpa only [map_ofNat, map_zero] using e.injective.ne (NeZero.ne (2 : F))

theorem generic_empty (ha : Anis a) (hb : Anis b) :
    Generic a b ∅ (RingHom.id F) 0 where
  left := ha
  right := hb
  nz := by simp
  const U c x hx ho := ⟨x, hx, fun u hu => ho _ ⟨u,hu,rfl⟩⟩
  frame _ _ _ _ _ := ⟨0, by simp⟩

theorem generic_extend [DecidableEq κ] [NeZero (2 : F)]
    {e : F →+* K} {t : κ → K} (h : Generic a b s e t) (i : κ) (hi : i ∉ s) :
    Generic a b (insert i s) ((algebraMap K (RatFunc K)).comp e)
      (Function.update (algebraMap K (RatFunc K) ∘ t) i RatFunc.X) := by
  let f := algebraMap K (RatFunc K)
  have := ne_two_map e
  have hti : t i = 0 := by
    by_contra he
    exact hi ((h.nz i).mp he)
  have hft : (f ∘ t) i = 0 := by rw [Function.comp_apply, hti, map_zero]
  refine ⟨anis_rational h.left, anis_rational h.right, ?_, ?_, ?_⟩
  · intro j
    by_cases he : j = i
    · subst j
      rw [Function.update_self]
      exact iff_of_true RatFunc.X_ne_zero (Finset.mem_insert_self _ _)
    rw [Function.update_of_ne he, Function.comp_apply, Finset.mem_insert,
      or_iff_right he, ← h.nz, map_ne_zero_iff _ f.injective]
  · intro U c x hx ho
    rw [extSet_comp] at ho
    obtain ⟨v,hv,hvo⟩ := specialize h.left (e c) x hx ho
    exact h.const U c v hv hvo
  intro U c x hx ho
  rw [extSet_comp] at ho
  change diag (f ∘ (e ∘ a)) x = f (e c) *
    diag (f ∘ (e ∘ b)) (Function.update (f ∘ t) i RatFunc.X) at hx
  rw [diag_update _ _ i hft, ← map_diag, mul_add, ← mul_assoc (f (e c)) ((f ∘ (e ∘ b)) i),
    Function.comp_apply, Function.comp_apply, ← map_mul, ← map_mul] at hx
  obtain ⟨v,w,hv,hw,hvw,hvo,hwo⟩ :=
    peel h.left (e c * e (b i)) (e c * diag (e ∘ b) t) x hx ho
  obtain ⟨z,hz,hzo⟩ := h.const U (c * b i) w (by rw [hw, map_mul]) hwo
  have he : diag (e ∘ a) (e ∘ z) = diag (e ∘ a) w := by
    rw [← map_diag,hz,map_mul,hw]
  obtain ⟨v',hv',hvo'⟩ := retarget h.left hvo hwo (orth_map e hzo) hvw he
  rw [← extSet_insert] at hvo'
  exact frame_insert hz hzo (h.frame _ c v' (hv'.trans hv) hvo')

theorem generic_exists [NeZero (2 : F)] (ha : Anis a) (hb : Anis b) (s : Finset κ) :
    ∃ (K : Type u) (_ : Field K) (e : F →+* K) (t : κ → K), Generic a b s e t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨F, inferInstance, _, _, generic_empty ha hb⟩
  | @insert i s hi ih =>
    obtain ⟨K,inst,e,t,h⟩ := ih
    exact ⟨RatFunc K, inferInstance, _, _, generic_extend h i hi⟩

def assemble (y : κ → ι → F) : (κ → F) →ₗ[F] (ι → F) where
  toFun g := ∑ j, g j • y j
  map_add' x z := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, mul_smul]

theorem pair_assemble (a u : ι → F) (y : κ → ι → F) (g : κ → F) :
    pair a u (assemble y g) = ∑ j, g j * pair a u (y j) := by
  change pair a u (∑ j, g j • y j) = _
  simp only [pair, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem frame_subform (hb : Anis b) (hc : c ≠ 0)
    (h : Frame a b U c Finset.univ) :
    ∃ T : (κ → F) →ₗ[F] (ι → F), Function.Injective T ∧
      ∀ g, diag a (T g) = c * diag b g := by
  obtain ⟨y,hy⟩ := h
  have hq (g : κ → F) : diag a (assemble y g) = c * diag b g := by
    rw [← pair_self,pair_assemble]
    unfold diag
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [pair_comm,pair_assemble,Finset.sum_eq_single_of_mem j hj]
    · rw [pair_self,(hy j hj).1]
      ring
    intro k hk hkj
    rw [(hy j hj).2.2 k hk hkj.symm,mul_zero]
  refine ⟨assemble y, ?_, hq⟩
  intro x z he
  apply sub_eq_zero.mp
  apply hb
  apply (mul_eq_zero.mp (show c * diag b (x-z) = 0 by
    rw [← hq,map_sub,he,sub_self]
    simp [diag])).resolve_left hc

theorem frame_dimension (hb : Anis b) (hc : c ≠ 0)
    (h : Frame a b U c Finset.univ) : Fintype.card κ ≤ Fintype.card ι := by
  obtain ⟨T,hT,_⟩ := frame_subform hb hc h
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hT

end Cassels
end QuadraticFormsAndSpinorGenera

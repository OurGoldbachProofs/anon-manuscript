import AllGenusPrimeTwist.GraphAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Two-dimensional switches in dual bases, with no product assumption on the
space of global solutions. All coordinates at one place use the same label. -/
namespace AllGenusPrimeTwist.Descent
open AllGenusPrimeTwist.Graph
open Finset
variable {K E I : Type} [Field K] [AddCommGroup E] [Module K E]

def dot (x y : V K) : K := x 0 * y 0 + x 1 * y 1

def polar (x y a b : V K) := dot x b + dot a y

def line (t : K × K) (x y : V K) := t.1 • y = t.2 • flipV x

def axis (b : Bool) (K : Type) [Field K] : K × K :=
  if b then (0,1) else (1,0)

theorem flip_zero : flipV (0 : V K) = 0 := by ext i; fin_cases i <;> simp [flipV]

theorem flip_inj (x : V K) (h : flipV x = 0) : x = 0 := by
  ext i
  fin_cases i
  · exact congrFun h 1
  · exact congrFun h 0

theorem zero_axis (x y : V K) : line (axis false K) x y ↔ y = 0 := by
  simp [line, axis]

theorem infinity_axis (x y : V K) : line (axis true K) x y ↔ x = 0 := by
  simp only [line, axis, ↓reduceIte, zero_smul, one_smul]
  exact ⟨fun h => flip_inj x h.symm, fun h => by rw [h,flip_zero]⟩

theorem line_isotropic [CharP K 2] (t : K × K) (ht : t.1 ≠ 0 ∨ t.2 ≠ 0)
    (x y a b : V K) (h : line t x y) (h' : line t a b) :
    polar x y a b = 0 := by
  by_cases he : t.1 = 0
  · have hn := ht.resolve_left (not_not.mpr he)
    unfold line at h h'
    rw [he, zero_smul] at h h'
    rw [flip_inj x ((smul_eq_zero.mp h.symm).resolve_left hn),
        flip_inj a ((smul_eq_zero.mp h'.symm).resolve_left hn)]
    simp [polar,dot]
  apply mul_left_cancel₀ he
  have aux (c : K) (v w : V K) : c * dot v w = dot v (c • w) := by
    simp [dot]; ring
  rw [polar, mul_add, mul_zero, aux, aux, show t.1 • b = _ from h', show t.1 • y = _ from h]
  simp [dot, flipV]
  grind

theorem line_linear (t : K × K) (c d : K) (x y a b : V K)
    (h : line t x y) (h' : line t a b) :
    line t (c • x + d • a) (c • y + d • b) := by
  have hf : flipV (c • x + d • a) = c • flipV x + d • flipV a := by
    ext i
    fin_cases i <;> simp [flipV]
  unfold line at *
  rw [hf, smul_add, smul_add, smul_comm t.1, smul_comm t.1,
    h, h', smul_comm c, smul_comm d]

def free (H : Submodule K E) (x y : I → E →ₗ[K] V K) (t : I → K × K) :=
  ∀ a ∈ H, (∀ i, line (t i) (x i a) (y i a)) → a = 0

variable [CharP K 2] [Fintype I] [DecidableEq I]

theorem step (H : Submodule K E) (x y : I → E →ₗ[K] V K)
    (hr : ∀ a ∈ H, ∀ b ∈ H, ∑ j, polar (x j a) (y j a) (x j b) (y j b) = 0)
    (t : I → K × K) (ht : ∀ j, (t j).1 ≠ 0 ∨ (t j).2 ≠ 0)
    (hf : free H x y t) (i : I) :
    ∃ d, free H x y (Function.update t i (axis d K)) := by
  by_contra! hn
  have h0 := hn false
  have h1 := hn true
  unfold free at h0 h1
  push Not at h0 h1
  obtain ⟨a,ha,ha',hna⟩ := h0
  obtain ⟨b,hb,hb',hnb⟩ := h1
  have hy : y i a = 0 := (zero_axis _ _).mp (by simpa using ha' i)
  have hx : x i b = 0 := (infinity_axis _ _).mp (by simpa using hb' i)
  have au (j : I) (hj : j ≠ i) : line (t j) (x j a) (y j a) := by
    simpa [Function.update_of_ne hj] using ha' j
  have bu (j : I) (hj : j ≠ i) : line (t j) (x j b) (y j b) := by
    simpa [Function.update_of_ne hj] using hb' j
  have na : x i a ≠ 0 := by
    intro h
    apply hna
    refine hf a ha (fun j => ?_)
    by_cases hj : j = i
    · subst j; simp [line, h, hy, flip_zero]
    exact au j hj
  have nb : y i b ≠ 0 := by
    intro h
    apply hnb
    refine hf b hb (fun j => ?_)
    by_cases hj : j = i
    · subst j; simp [line, h, hx, flip_zero]
    exact bu j hj
  have hp := hr a ha b hb
  rw [sum_eq_single i (fun j _ hj =>
    line_isotropic (t j) (ht j) _ _ _ _ (au j hj) (bu j hj)) (by simp)] at hp
  simp only [polar, hx, hy, dot, Pi.zero_apply, zero_mul, add_zero] at hp
  obtain ⟨c,hc⟩ := rescale nb hp
  let v := (t i).1 • a + ((t i).2 * c) • b
  have xv : x i v = (t i).1 • x i a := by simp [v,hx]
  have yv : y i v = (t i).2 • flipV (x i a) := by simp [v,hy,mul_smul,hc]
  have hv : v = 0 := by
    apply hf v (H.add_mem (H.smul_mem _ ha) (H.smul_mem _ hb))
    intro j
    by_cases hj : j = i
    · subst j
      rw [xv,yv]
      unfold line
      ext l
      fin_cases l <;> simp [flipV, mul_left_comm]
    simp only [v,map_add,map_smul]
    exact line_linear _ _ _ _ _ _ _ (au j hj) (bu j hj)
  rw [hv, map_zero] at xv yv
  rcases ht i with h | h
  · exact na ((smul_eq_zero.mp xv.symm).resolve_left h)
  exact na (flip_inj _ ((smul_eq_zero.mp yv.symm).resolve_left h))

theorem binary (H : Submodule K E) (x y : I → E →ₗ[K] V K)
    (hr : ∀ a ∈ H, ∀ b ∈ H, ∑ j, polar (x j a) (y j a) (x j b) (y j b) = 0)
    (t : I → K × K) (ht : ∀ j, (t j).1 ≠ 0 ∨ (t j).2 ≠ 0)
    (hf : free H x y t) :
    ∃ d : I → Bool, free H x y (fun j => axis (d j) K) := by
  have cut (S : Finset I) : ∃ u, free H x y u ∧
      (∀ j, (u j).1 ≠ 0 ∨ (u j).2 ≠ 0) ∧ ∀ j ∈ S, ∃ b, u j = axis b K := by
    induction S using Finset.induction_on with
    | empty => exact ⟨t,hf,ht,by simp⟩
    | @insert i S hi ih =>
      obtain ⟨u,hu,hn,hS⟩ := ih
      obtain ⟨b, hb⟩ := step H x y hr u hn hu i
      refine ⟨_, hb, fun j => ?_, fun j hj => ?_⟩
      · by_cases h : j = i
        · subst j; cases b <;> simp [axis]
        simpa [Function.update_of_ne h] using hn j
      rcases mem_insert.mp hj with rfl | h
      · exact ⟨b, by simp⟩
      rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ h))]
      exact hS _ h
  obtain ⟨u,hu,_,hs⟩ := cut univ
  choose d hd using fun j => hs j (mem_univ _)
  exact ⟨d, by rwa [show (fun j => axis (d j) K) = u from (funext hd).symm]⟩

end AllGenusPrimeTwist.Descent

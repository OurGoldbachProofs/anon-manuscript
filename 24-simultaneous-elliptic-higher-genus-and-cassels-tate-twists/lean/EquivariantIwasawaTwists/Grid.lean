import EquivariantIwasawaTwists.Laurent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EquivariantIwasawaTwists
namespace Laurent
open Matrix Polynomial Finset
noncomputable section

variable {K I J : Type} [Field K] [Fintype I] [DecidableEq I]

def thin (B : Matrix I I K[X]) : Prop :=
  (∃ u v, B = vecMulVec u v) ∨ ∃ u v w t, B = vecMulVec u v + vecMulVec w t

omit [Fintype I] [DecidableEq I] in
theorem wedge (u v : I → K[X]) :
    thin (vecMulVec u v - vecMulVec v u) := by
  refine Or.inr ⟨u,v,-v,u,?_⟩
  ext i j
  simp [vecMulVec,sub_eq_add_neg]

theorem choose (A B : Matrix I I K[X]) (hb : thin B) (z : K) (r : ℕ)
    (odd : (2:K) ≠ 0) (h : read (A + C z • B).det r ≠ 0) :
    ∃ c : K, (c = 0 ∨ c = 1 ∨ c = -1) ∧
      ((∃ u v, B = vecMulVec u v) → c = 0 ∨ c = 1) ∧ read (A + C c • B).det r ≠ 0 := by
  by_cases one : ∃ u v, B = vecMulVec u v
  · obtain ⟨u,v,rfl⟩ := one
    by_cases a : read A.det r = 0
    · refine ⟨1,Or.inr (Or.inl rfl),fun _ => Or.inr rfl,?_⟩
      rw [map_one,one_smul]
      intro e
      rw [affine,a,e,mul_zero,mul_zero,add_zero] at h
      exact h rfl
    exact ⟨0,Or.inl rfl,fun _ => Or.inl rfl,by simpa using a⟩
  obtain ⟨u,v,w,t,e⟩ := hb.resolve_left one
  rw [e] at h
  obtain ⟨c,hc,hz⟩ := odd_cross A u v w t z r odd h
  exact ⟨c,hc,fun a => (one a).elim,by rw [e]; exact hz⟩

def joint (A : Matrix I I K[X]) (B : J → Matrix I I K[X]) (s : Finset J) (z : J → K) :=
  A + ∑ i ∈ s, C (z i) • B i

theorem descend (A : Matrix I I K[X]) (B : J → Matrix I I K[X]) (s : Finset J)
    (hb : ∀ i, thin (B i)) (odd : (2:K) ≠ 0) (z : J → K) (r : ℕ)
    (h : read (joint A B s z).det r ≠ 0) :
    ∃ w : J → K, (∀ i, (w i = 0 ∨ w i = 1 ∨ w i = -1) ∧
      ((∃ u v, B i = vecMulVec u v) → w i = 0 ∨ w i = 1)) ∧
      read (joint A B s w).det r ≠ 0 := by
  classical
  unfold joint at *
  induction s using Finset.induction_on generalizing A with
  | empty =>
    exact ⟨fun _ => 0,fun _ => ⟨Or.inl rfl,fun _ => Or.inl rfl⟩,by simpa using h⟩
  | @insert i s hi ih =>
    rw [sum_insert hi,← add_assoc,add_right_comm] at h
    obtain ⟨c,hc,b,v⟩ := choose _ _ (hb i) _ _ odd h
    rw [add_right_comm] at v
    obtain ⟨w,hw,g⟩ := ih _ v
    refine ⟨Function.update w i c,fun j => ?_,?_⟩
    · by_cases e : j = i
      · subst j; rw [Function.update_self]; exact ⟨hc,b⟩
      rw [Function.update_of_ne e]
      exact hw j
    have eq : ∑ j ∈ s, C (Function.update w i c j) • B j = ∑ j ∈ s, C (w j) • B j :=
      sum_congr rfl fun j hj => by rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
    rwa [sum_insert hi,Function.update_self,eq,← add_assoc]

theorem grid {p : ℕ} [Fact p.Prime] [CharP K p] [DecidableEq J]
    (f : (J → K) → K) (s : Finset J) (z : J → K) (nz : f z ≠ 0)
    (low : ∀ w i, ∃ g : K[X], g.natDegree < p ∧ ∀ t, f (Function.update w i t) = g.eval t) :
    ∃ w, f w ≠ 0 ∧ ∀ i ∈ s, ∃ a : ZMod p, w i = ZMod.castHom (dvd_refl p) K a := by
  induction s using Finset.induction_on with
  | empty => exact ⟨z,nz,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨w,hw,good⟩ := ih
    obtain ⟨g,hg,rel⟩ := low w i
    let j := ZMod.castHom (dvd_refl p) K
    have some : ∃ a, g.eval (j a) ≠ 0 := by
      by_contra! bad
      have eq := g.eq_zero_of_natDegree_lt_card_of_eval_eq_zero j.injective bad
        (by rw [ZMod.card]; exact hg)
      have e := rel (w i)
      simp [eq] at e
      exact hw e
    obtain ⟨a,ha⟩ := some
    refine ⟨Function.update w i (j a),by rw [rel]; exact ha,fun u hu => ?_⟩
    rcases mem_insert.mp hu with rfl | h
    · exact ⟨a,Function.update_self _ _ _⟩
    rw [Function.update_of_ne (show u ≠ i from fun e => hi (e ▸ h))]
    exact good _ h

theorem sharp (p : ℕ) [Fact p.Prime] :
    (X^p-X : (ZMod p)[X]) ≠ 0 ∧ (X^p-X : (ZMod p)[X]).natDegree = p ∧
    ∀ z : ZMod p, (X^p-X : (ZMod p)[X]).eval z = 0 := by
  have hp := (Fact.out : p.Prime).one_lt
  refine ⟨X_pow_sub_X_ne_zero hp,?_,fun z => by simp [ZMod.pow_card]⟩
  rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X,natDegree_X_pow]; exact hp),
    natDegree_X_pow]

end
end Laurent

end EquivariantIwasawaTwists

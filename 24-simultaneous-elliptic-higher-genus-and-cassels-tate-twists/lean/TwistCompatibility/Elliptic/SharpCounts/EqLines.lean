import TwistCompatibility.Elliptic.Boundary.Eq9Counting

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TwistCompatibility.Elliptic.SharpCounts
open Matrix Module Finset
open scoped Classical
open TwistCompatibility.Upstream.Frequency
open Boundary.EqNine
variable {K : Type} [Field K] {n : ℕ}

variable [CharP K 2] (G : Matrix (Fin n) (Fin n) K)

omit [CharP K 2] in
theorem entry (t : Col K n) (i j : Fin n) :
    phase G t i j = t i * G i j + t j * G j i + (if i = j then t i else 0) := by
  simp [phase,diagonal_apply,mul_comm]

theorem diag (t : Col K n) (i : Fin n) : phase G t i i = t i := by
  rw [entry,ite_eq_left rfl,CharTwo.add_self_eq_zero,zero_add]

theorem zero_of_rank_zero {t : Col K n} (h : (phase G t).rank = 0) : t = 0 := by
  funext i
  by_contra ne
  let a : Fin 1 → Fin n := fun _ => i
  have hn : ((phase G t).submatrix a a).det ≠ 0 := by
    rw [det_fin_one,submatrix_apply,diag]
    exact ne
  have hb := (phase G t).rank_submatrix_le a a
  rw [h,rank_of_det_ne_zero hn,Fintype.card_fin] at hb
  exact absurd hb (by decide)

theorem minor {t : Col K n} (ht : (phase G t).rank ≤ 1) (i j : Fin n) :
    phase G t i j ^ 2 = t i * t j := by
  let a : Fin 2 → Fin n := ![i,j]
  have hz : ((phase G t).submatrix a a).det = 0 := by
    by_contra ne
    have he := ((phase G t).rank_submatrix_le a a).trans ht
    rw [rank_of_det_ne_zero ne,Fintype.card_fin] at he
    exact absurd he (by decide)
  have hs : phase G t j i = phase G t i j := congrArg (fun M => M i j) (phaseSymmetric G t)
  simp only [det_fin_two,submatrix_apply,a,cons_val_zero,cons_val_one,diag,hs] at hz
  rw [sq]
  exact (sub_eq_zero.mp hz).symm

def square (v : Col K n) : Col K n := fun i => v i ^ 2

theorem expand {v : Col K n} (h : (phase G (square v)).rank ≤ 1) (i j : Fin n) :
    phase G (square v) i j = v i * v j := by
  apply frobenius_inj K 2
  rw [frobenius_def,frobenius_def,minor G h,mul_pow]
  rfl

variable {J : Type} [Fintype J] {v : J → Col K n}

theorem sum_phase (c : J → K) (i j : Fin n) :
    phase G (square (∑ k, c k • v k)) i j =
      ∑ k, c k ^ 2 * phase G (square (v k)) i j := by
  have h (a : Fin n) : square (∑ k, c k • v k) a = ∑ k, c k ^ 2 * square (v k) a := by
    simp only [square,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← frobenius_def,map_sum,map_mul]
  simp only [entry,h,sum_mul,← sum_add_distrib,mul_add]
  split <;> simp [mul_assoc,← sum_add_distrib]

theorem one_line (h : LinearIndependent K v) (hv : ∀ j, (phase G (square (v j))).rank ≤ 1)
    (w : Col K n) (hw : (phase G (square w)).rank = 1)
    (c : J → K) (e : ∑ i, c i • v i = w) : ∃ (j : J) (a : K), w = a • v j := by
  have ne : ∃ j, c j ≠ 0 := by
    by_contra! hh
    simp [hh] at e
    rw [← e,show square (0 : Col K n) = 0 by ext; simp [square]] at hw
    have hz : phase G 0 = 0 := by ext; simp [entry]
    rw [hz,rank_zero] at hw
    contradiction
  obtain ⟨j,hj⟩ := ne
  refine ⟨j,c j,?_⟩
  funext i
  have key : (∑ k, (w i * c k) • v k) = ∑ k, (c k^2 * v k i) • v k := by
    funext a
    have ht := sum_phase G (v := v) c i a
    rw [e,expand G hw.le] at ht
    simp only [expand G (hv _)] at ht
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum]
    have he := congrFun e a
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he
    rw [he,ht]
  have he := (Fintype.linearIndependent_iffₛ.mp h _ _ key) j
  change w i = c j * v j i
  apply mul_right_cancel₀ hj
  rw [he]
  ring

variable [Fintype K]

theorem rank_one_count :
    (univ.filter fun t => (phase G t).rank = 1).card ≤ n * Fintype.card K := by
  let S := univ.filter fun t => (phase G t).rank = 1
  choose v hv using fun t : ↥S => roots t.val
  have ht (t : ↥S) : square (v t) = t.val := funext (hv t)
  have hr (t : ↥S) : (phase G (square (v t))).rank = 1 := by
    rw [ht]; exact (mem_filter.mp t.property).2
  obtain ⟨s,_,_,hs,hl⟩ := exists_linearIndepOn_extension
    (show LinearIndepOn K v ∅ from linearIndepOn_empty K v) (Set.empty_subset Set.univ)
  let b : ↥s → Col K n := fun i => v i
  have hi : LinearIndependent K b := hl.linearIndependent_restrict
  have hcard : Fintype.card ↥s ≤ n := by simpa [Col] using hi.fintype_card_le_finrank
  let f : ↥s × K → Col K n := fun u => square (u.2 • b u.1)
  refine (card_le_card_of_surjOn (s := univ) f ?_).trans ?_
  · intro t h
    let u : ↥S := ⟨t,h⟩
    have hm : v u ∈ Submodule.span K (Set.range b) := by
      rw [show b = v ∘ Subtype.val from rfl,Set.range_comp,Subtype.range_coe]
      exact hs ⟨u,Set.mem_univ _,rfl⟩
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm
    obtain ⟨j,a,ha⟩ := one_line G hi (fun j => (hr j).le) _ (hr u) c hc
    exact ⟨(j,a),mem_univ _,(congrArg square ha.symm).trans (ht u)⟩
  rw [card_univ,Fintype.card_prod]
  exact Nat.mul_le_mul_right _ hcard

end TwistCompatibility.Elliptic.SharpCounts

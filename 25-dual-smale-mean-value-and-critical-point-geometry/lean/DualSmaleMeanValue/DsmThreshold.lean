module
public import DualSmaleMeanValue.DsmBimodal
public import DualSmaleMeanValue.DsmSchur

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
open Polynomial Complex
open scoped ComplexConjugate
namespace DualSmaleMeanValue

lemma pad_diagonal {n m : ℕ} (h : n ≤ m) {w : ℂ} (he : diag n w = 0) :
    ∃ u : ℂ, ‖u‖ ≤ ‖w‖ ∧ diag m u = 0 := by
  let s := Multiset.replicate n (1:ℂ) + Multiset.replicate (m-n) (0:ℂ)
  have hs : ∀ z ∈ s, ‖z‖ ≤ 1 := by
    intro z hz
    rcases Multiset.mem_add.mp hz with ha | ha <;>
      rw [(Multiset.mem_replicate.mp ha).2] <;> simp
  obtain ⟨z,hz,e⟩ := grace_disk 1 (-C w*X) s hs (times area (1-X))
  refine ⟨z*w,by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hz,?_⟩
  have hc : s.card = m := by simp only [s,Multiset.card_add,Multiset.card_replicate]; omega
  rw [hc,times_apply,times_apply] at e
  dsimp only [s] at e
  rw [Multiset.map_add,Multiset.prod_add,Multiset.map_replicate,Multiset.map_replicate,
    Multiset.prod_replicate,Multiset.prod_replicate,lin,lin,lin,map_one,map_zero,
    zero_mul,add_zero,one_pow,mul_one,one_mul,neg_mul,mul_neg,← mul_assoc (C z),
    ← map_mul,← sub_eq_add_neg,← sub_eq_add_neg] at e
  exact e.trans he

theorem diagonal_threshold (n : ℕ) :
    (∃ w : ℂ, ‖w‖ < 1 ∧ w ≠ 0 ∧ diag n w = 0) ↔ 8 ≤ n := by
  constructor
  · rintro ⟨w,hw,_,he⟩
    by_contra hn
    obtain ⟨u,hu,eu⟩ := pad_diagonal (show n ≤ 7 by omega) he
    exact zero_free_nine (hu.trans hw.le) eu
  · intro hn
    obtain ⟨w,_,hw,_,he⟩ := zero_ten
    obtain ⟨u,hu,eu⟩ := pad_diagonal hn he
    exact ⟨u,hu.trans_lt hw,by intro e; rw [e,diag_zero] at eu; norm_num at eu,eu⟩

theorem nearest_threshold {d : ℕ} (hd : 2 ≤ d) : NearestZero d ↔ 10 ≤ d := by
  constructor
  · rintro ⟨P,h,h1,he,hmin,_⟩
    obtain ⟨s,hc,hs,eq⟩ := h.secant h1
    let t := s.map fun a => (1:ℂ)/a
    have ht : ∀ w ∈ t, ‖w‖ ≤ 1 := by
      intro w hw
      obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hw
      by_cases e : a = 1
      · simp [e]
      have he' : Crit P a := (mem_roots h.der_ne).mp (by
        rw [hs]; exact Multiset.mem_cons_of_mem ha)
      rw [norm_div,norm_one]
      exact (div_le_one (norm_pos_iff.mpr (h.crit_ne he'))).mpr (hmin _ he' e).le
    obtain ⟨z,hz,ez⟩ := grace_disk 1 (-X) t ht (times area (1-X))
    have hcard : t.card = d-2 := by simp [t,hc]
    rw [times_apply,times_apply,hcard,show lin 1 (-X) = (fun w => 1-C w*X) by
      funext w; rw [lin,mul_neg,sub_eq_add_neg]] at ez
    have hq : diag (d-2) z = 0 := ez.trans (eq.symm.trans (by rw [he,zero_div]))
    by_contra hn
    obtain ⟨u,hu,eu⟩ := pad_diagonal (show d-2 ≤ 7 by omega) hq
    exact zero_free_nine (hu.trans hz) eu
  · intro hn
    obtain ⟨w,hw,hw0,e⟩ := (diagonal_threshold (d-2)).mpr (by omega)
    have hp : 0 < d-2 := by omega
    have h1 := (bimodal_points hp hw0).mpr (Or.inl rfl)
    have hc : d-2+2 = d := by omega
    refine ⟨bimodal (d-2) w, ?_, h1, (bimodal_first _ _).trans e, ?_,?_⟩
    · have h := bimodal_normal (d-2) hw0
      rw [hc] at h
      exact h
    · intro z hz he
      rw [((bimodal_points hp hw0).mp hz).resolve_left he,norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.mpr hw0)).mpr hw
    · have sh := bimodal_sharp hp hw0
      rw [hc] at sh
      rcases sh with l | ⟨c,cn,eq⟩
      · exact l
      · have he := (bimodal_first (d-2) w).trans e
        rw [eq] at he h1
        have hq := model_value hd cn h1
        rw [he,zero_div] at hq
        exact False.elim (one_div_ne_zero (by exact_mod_cast
          (show d ≠ 0 by omega) : (d:ℂ) ≠ 0) hq.symm)

#print axioms pad_diagonal
#print axioms diagonal_threshold
#print axioms nearest_threshold

end DualSmaleMeanValue

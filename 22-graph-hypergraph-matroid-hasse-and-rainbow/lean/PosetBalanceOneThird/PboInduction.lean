import PosetBalanceOneThird.PboBase
import PosetBalanceOneThird.PboTransport

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PosetBalanceOneThird

noncomputable section
variable {α : Type*} [PartialOrder α] [DecidableEq α] [DecidableLT α]
variable [Fintype α] (z : α) (s : Finset α) (u : Bool → ℝ) (f : Finset α → ℝ)

theorem pull_squares (x : Move α → ℝ) (k : Move α) (hk : ready z s k) :
    u k.1 * (∑ i, (x ∘ proj z s k) i ^ 2 * row (chart z (cut s k) u f) 1 i) =
      row (chart z s u (step z u f)) (fun i => x i ^ 2) k := by
  rw [inherit_row z s u f _ k hk]
  rfl

theorem pull_bound (hf : ∀ t : Finset α, t.card + 3 = s.card → 0 < f t)
    (hu : ∀ b, 0 < u b) (x : Move α → ℝ) :
    form (chart z s u (step z u f)) x x ≤
      ∑ k : Move α, if ready z s k then
        u k.1 * form (chart z (cut s k) u f) (x ∘ proj z s k) (x ∘ proj z s k) else 0 := by
  let A := chart z s u (step z u f)
  have he : (∑ k, row A (fun i => x i ^ 2) k) = ∑ i, x i ^ 2 * row A 1 i := by
    simpa only [form, Pi.one_apply, one_mul] using
      form_comm A (chart_symm z s u _) 1 (fun i => x i ^ 2)
  have h := transport z s u f x hf hu
  simp_rw [chart_loss] at h
  have h' (k : Move α) :
      (if ready z s k then u k.1 *
        (2 * ((∑ i, (x ∘ proj z s k) i ^ 2 * row (chart z (cut s k) u f) 1 i) -
        form (chart z (cut s k) u f) (x ∘ proj z s k) (x ∘ proj z s k))) else 0) =
      2 * (row A (fun i => x i ^ 2) k - if ready z s k then
        u k.1 * form (chart z (cut s k) u f) (x ∘ proj z s k) (x ∘ proj z s k) else 0) := by
    by_cases hk : ready z s k
    · rw [ite_eq_left hk, ite_eq_left hk, mul_left_comm, mul_sub, pull_squares z s u f x k hk]
    simp [A, chart_row, hk]
  simp_rw [h'] at h
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, he] at h
  unfold A at h
  linarith only [h]

theorem local_bound (hu : ∀ b, 0 < u b) (x : Move α → ℝ) (k : Move α)
    (hh : ready z s k → hyp (chart z (cut s k) u f))
    (hp : ready z s k → 0 < form (chart z (cut s k) u f) 1 1) :
    (if ready z s k then
      u k.1 * form (chart z (cut s k) u f) (x ∘ proj z s k) (x ∘ proj z s k) else 0) ≤
      walk (chart z s u (step z u f)) x k * row (chart z s u (step z u f)) x k := by
  by_cases hk : ready z s k
  · let B := chart z (cut s k) u f
    have e : row (chart z s u (step z u f)) 1 k = u k.1 * form B 1 1 := by
      rw [chart_degree,ite_eq_left hk,chart_total]
    have h := hh hk 1 (x ∘ proj z s k) (hp hk)
    rw [form_comm B (chart_symm z _ _ _) 1 (x ∘ proj z s k)] at h
    rw [ite_eq_left hk,walk, e, inherit_row z s u f x k hk,div_mul_eq_mul_div]
    apply (le_div_iff₀ (mul_pos (hu _) (hp hk))).mpr
    unfold B at h
    convert mul_le_mul_of_nonneg_left h (sq_nonneg (u k.1)) using 1 <;> ring
  simp [hk,chart_row]

theorem positive_chart (us : List (Bool → ℝ))
    (hw : ∀ v ∈ us, ∀ b, 0 < v b) (hl : us.length + 2 = s.card) :
    ∀ v, hyp (chart z s v (paths z us)) := by
  induction us generalizing s with
  | nil =>
    intro v
    exact rescale z s 1 1 (fun _ => zero_lt_one) (base_hyp z s hl.symm) v
  | cons w us ih =>
    have hw' : ∀ v ∈ us, ∀ b, 0 < v b := fun v hv => hw v (List.mem_cons_of_mem _ hv)
    have hw0 := hw w (List.mem_cons_self ..)
    rw [List.length_cons] at hl
    have hd : ∀ v ∈ w::w::us, ∀ b, 0 < v b := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl|h
      · exact hw0
      exact hw v h
    have ht : ∀ v ∈ w::w::w::us, ∀ b, 0 < v b := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl|h
      · exact hw0
      exact hd v h
    have hf (t : Finset α) (ht : t.card + 2 = s.card) : 0 < paths z (w::us) t :=
      paths_pos _ hw (by simp only [List.length_cons]; omega)
    have hh (k : Move α) (hk : ready z s k) :
        hyp (chart z (cut s k) w (paths z us)) :=
      ih (cut s k) hw' (by rw [cut_len hk]; omega) w
    have hp (k : Move α) (hk : ready z s k) :
        0 < form (chart z (cut s k) w (paths z us)) 1 1 := by
      rw [chart_total]
      exact paths_pos (w::w::us) hd
        (by simp only [List.length_cons,cut_len hk]; omega)
    apply rescale z s w _ hw0
    apply atlas _ (chart_symm z s w _) (chart_nonneg z s w _ hw0 hf)
      (chart_connected z s w _ hw0 hf (by omega))
    · rw [chart_total]
      exact paths_pos (w::w::w::us) ht
        (by simp only [List.length_cons]; omega)
    intro x
    have hn (t : Finset α) (ht : t.card + 3 = s.card) : 0 < paths z us t :=
      paths_pos _ hw' (by omega)
    exact (pull_bound z s w (paths z us) hn hw0 x).trans
      (Finset.sum_le_sum fun k _ => local_bound z s w _ hw0 x k (hh k) (hp k))

end
end PosetBalanceOneThird

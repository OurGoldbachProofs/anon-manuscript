module
public import InterlacingAndEntropy.MatchingSelection

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Matching
open Complex Polynomial
open scoped Real


variable {M N : Multiset ℂ}

def potential (M : Multiset ℂ) (t : ℝ) := (M.map fun z => 1 / (t - z.re)).sum

theorem potential_nonneg (hn : ∀ z ∈ M, z.re < 0) : 0 ≤ potential M 0 := by
  apply Multiset.sum_nonneg
  intro r hr
  obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hr
  exact div_nonneg zero_le_one (sub_nonneg.mpr (hn z hz).le)

theorem peak (h : M ≠ 0) :
    ∃ a M', M = a ::ₘ M' ∧ ∀ z ∈ M', z.re ≤ a.re := by
  classical
  obtain ⟨a,ha,hm⟩ := Multiset.exists_max_image Complex.re h
  exact ⟨a,M.erase a,(Multiset.cons_erase ha).symm,fun z hz => hm z (Multiset.mem_of_mem_erase hz)⟩

theorem above_eq_zero {x : ℝ} : above M x = 0 ↔ ∀ r ∈ M, r.re ≤ x := by
  simp [above,Multiset.card_eq_zero,Multiset.filter_eq_nil]

theorem above_cons_le (M : Multiset ℂ) (a : ℂ) (x : ℝ) :
    above (a ::ₘ M) x ≤ above M x + 1 := by
  unfold above
  by_cases h : x < a.re
  · rw [Multiset.filter_cons_of_pos (p := fun r : ℂ => x < r.re) M h,Multiset.card_cons]
  rw [Multiset.filter_cons_of_neg (p := fun r : ℂ => x < r.re) M h]
  omega

theorem drop_peak {a : ℂ} (ha : ∀ z ∈ M, z.re ≤ a.re)
    (h : ∀ x, above (a ::ₘ M) x ≤ above N x + 1) :
    ∀ x, above M x ≤ above N x := by
  intro x
  by_cases hh : x < a.re
  · have hh' : above (a ::ₘ M) x = above M x + 1 := by
      simp only [above,Multiset.filter_cons_of_pos (p := fun r : ℂ => x < r.re) M hh,
        Multiset.card_cons]
    exact Nat.le_of_succ_le_succ (hh'.symm.trans_le (h x))
  · rw [above_eq_zero.mpr (fun z hz => (ha z hz).trans (le_of_not_gt hh))]
    exact Nat.zero_le _

theorem potential_le {t : ℝ} (ht : 0 ≤ t) (hn : ∀ z ∈ N, z.re < 0)
    (h : ∀ x, above M x ≤ above N x) : potential M t ≤ potential N 0 := by
  induction M using Multiset.strongInductionOn generalizing N with
  | _ M ih =>
    by_cases hm : M = 0
    · simpa [hm,potential] using potential_nonneg hn
    obtain ⟨a,T,rfl,ha⟩ := peak hm
    have hh : ∀ x, above N x = 0 → a.re ≤ x := by
      intro x hx
      have he := Nat.eq_zero_of_le_zero ((h x).trans_eq hx)
      exact above_eq_zero.mp he a (Multiset.mem_cons_self ..)
    have hne : N ≠ 0 := by
      intro hN
      have := hh (a.re - 1) (by simp [hN,above])
      linarith
    obtain ⟨b,U,rfl,hb⟩ := peak hne
    have hab : a.re ≤ b.re := hh b.re (above_eq_zero.mpr (by simpa using hb))
    have htail := drop_peak (N := U) ha (fun x => (h x).trans (above_cons_le U b x))
    have hi := ih T (Multiset.lt_cons_self _ a) (N := U)
      (fun z hz => hn z (Multiset.mem_cons_of_mem hz)) htail
    have hb' := hn b (Multiset.mem_cons_self ..)
    simp only [potential, Multiset.map_cons,Multiset.sum_cons]
    exact add_le_add (div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)) hi

theorem potential_bound {t : ℝ} (ht : 0 < t) (hm : ∀ z ∈ M, z.re < 0)
    (hn : ∀ z ∈ N, z.re < 0) (h : ∀ x, above M x ≤ above N x + 1) :
    potential M t < 1 / t + potential N 0 := by
  by_cases he : M = 0
  · have := potential_nonneg hn
    rw [he, show potential 0 t = 0 by simp [potential]]
    positivity
  obtain ⟨a,T,rfl,ha⟩ := peak he
  have hp := hm a (Multiset.mem_cons_self ..)
  have hl := potential_le ht.le hn (drop_peak ha h)
  simp only [potential,Multiset.map_cons, Multiset.sum_cons]
  exact add_lt_add_of_lt_of_le (div_lt_div_of_pos_left zero_lt_one ht (by linarith)) hl

theorem real_sum (M : Multiset ℂ) (hm : ∀ z ∈ M, z.im = 0) (t : ℝ) :
    (M.map (fun z => 1 / ((t : ℂ) - z))).sum = (potential M t : ℂ) := by
  induction M using Multiset.induction_on with
  | empty => simp [potential]
  | cons a M ih =>
    have he : (a.re : ℂ) = a := Complex.ext rfl (by simp [hm a (by simp)])
    have hi := ih (fun z hz => hm z (Multiset.mem_cons_of_mem hz))
    simp only [potential,Multiset.map_cons,Multiset.sum_cons,ofReal_add,ofReal_div,ofReal_sub,
      ofReal_one,he] at hi ⊢
    rw [hi]

theorem log_derivative {p : ℂ[X]} (hp : p.Monic) (hr : RealSplit p) (t : ℝ)
    (ht : p.eval (t:ℂ) ≠ 0) :
    (p.derivative.eval (t:ℂ) / p.eval (t:ℂ)).re = potential p.roots t := by
  rw [(IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero ht,real_sum _ (hr.roots hp),
    ofReal_re]

/-- Shifted comparison of logarithmic derivatives. Only the top root
can contribute the extra term. This also holds for degree zero. -/
theorem barrier (p q : ℂ[X]) (hp : p.Monic) (hq : q.Monic)
    (hp' : RealSplit p) (hq' : RealSplit q) (hd : q.natDegree = p.natDegree)
    (hc : Compatible q p) (hc0 : ∀ z : ℂ, p.IsRoot z → z.re < 0)
    (hq0 : 0 < (q.eval 0).re) :
    (∀ z : ℂ, q.IsRoot z → z.re < 0) ∧
    ∀ t : ℝ, 0 < t → (q.derivative.eval (t:ℂ) / q.eval (t:ℂ)).re <
      1 / t + (p.derivative.eval 0 / p.eval 0).re := by
  have h := hc.above_le hq hp hq' hp' hd
  have hpc : Cap p 0 := fun z hz => (hc0 z hz).le
  have hqc : Cap q 0 := by
    apply (cap_iff hq).mpr
    have ht := h 0
    rw [(cap_iff hp).mp hpc] at ht
    by_contra hn
    have he := nonpos_of_one hq hq' (show above q.roots 0 = 1 by omega)
    rw [ofReal_zero] at he
    exact hq0.not_ge he
  have hqn : ∀ z : ℂ, q.IsRoot z → z.re < 0 := by
    intro z hz
    refine (hqc z hz).lt_of_ne ?_
    intro he
    have hz' : z = 0 := Complex.ext he (hq' z hz)
    rw [hz',IsRoot.def] at hz
    simp [hz] at hq0
  refine ⟨hqn, ?_⟩
  intro t ht
  have hqt : q.eval (t:ℂ) ≠ 0 := fun he => ht.le.not_gt (hqn _ (IsRoot.def.mpr he))
  have hpt : p.eval ((0:ℝ):ℂ) ≠ 0 :=
    fun he => (lt_irrefl 0) (hc0 _ (IsRoot.def.mpr he))
  have he := log_derivative hp hp' 0 hpt
  rw [ofReal_zero] at he
  rw [he,log_derivative hq hq' t hqt]
  exact potential_bound ht (fun z hz => hqn z ((mem_roots hq.ne_zero).mp hz))
    (fun z hz => hc0 z ((mem_roots hp.ne_zero).mp hz)) h

end InterlacingAndEntropy.Matching

import ErdosHajnalBlockadesAndSixVertexSystems.EhbCGraph

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {n x i j : ℕ}

theorem start_step (n : ℕ) : start (n+1) = start n + n := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold start
    simp only [Nat.add_sub_cancel, Nat.mul_succ, Nat.succ_mul]
    omega

theorem start_mono {k : ℕ} (h : j ≤ k) : start j ≤ start k := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [start_step]; omega

theorem index_bound (h : i < j) (hj : j < n) : start j + i < start n := by
  have b := start_mono hj
  rw [start_step] at b
  omega

/-- Binary interpolation, including the zero-length string. -/
theorem mask_exists (n : ℕ) (f : ℕ → Bool) :
    ∃ m, m < 2 ^ n ∧ ∀ i, i < n → m.testBit i = f i := by
  induction n with
  | zero => exact ⟨0, by decide, by simp⟩
  | succ n ih =>
    obtain ⟨m, hm, a⟩ := ih
    cases h : f n with
    | false =>
      refine ⟨m, by rw [Nat.pow_succ]; omega, fun i hi => ?_⟩
      by_cases e : i = n
      · rw [e, h, Nat.testBit_lt_two_pow hm]
      exact a _ (by omega)
    | true =>
      refine ⟨2^n + m, by rw [Nat.pow_succ]; omega, fun i hi => ?_⟩
      by_cases e : i = n
      · rw [e, h, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hm]; rfl
      rw [Nat.testBit_two_pow_add_gt (show i < n by omega), a i (by omega)]

def appendCode (n x t : ℕ) : ℕ := 2 ^ start n * t + x

theorem column_old {t : ℕ} (h : x < 2 ^ start n) (i j : Fin n) :
    link (appendCode n x t) i j = link x i j := by
  have step (a b : Fin n) (ab : a < b) :
      link (appendCode n x t) a b = link x a b := by
    rw [link_asc _ ab, link_asc x ab, appendCode, Nat.testBit_two_pow_mul_add _ h,
      ite_eq_left (index_bound ab b.isLt)]
  rcases lt_trichotomy i j with a|a|a
  · exact step i j a
  · rw [a, link_diag, link_diag]
  · rw [link_symm, step j i a, link_symm]

theorem column_last {t : ℕ} (h : x < 2 ^ start n) (i : Fin n) :
    link (appendCode n x t) i n = t.testBit i := by
  rw [link_asc _ i.isLt, appendCode, Nat.testBit_two_pow_mul_add _ h, ite_eq_right (by omega),
    Nat.add_sub_cancel_left]

def fixLast (e : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  finSuccEquivLast.trans ((Equiv.optionCongr e).trans finSuccEquivLast.symm)

theorem column_lift (G : SimpleGraph (Fin (n+1))) (hx : x < 2 ^ start n)
    (e : SimpleGraph.Iso (graph n x) (G.comap Fin.castSucc)) :
    ∃ t, t < 2^n ∧ Same (graph (n+1) (appendCode n x t)) G := by
  classical
  let f (i : ℕ) := if h : i < n then decide (G.Adj (e ⟨i,h⟩).castSucc (Fin.last n)) else false
  obtain ⟨t, ht, a⟩ := mask_exists n f
  let u := fixLast e.toEquiv
  have last (i : Fin n) : G.Adj (u i.castSucc) (u (Fin.last n)) ↔
      (graph (n+1) (appendCode n x t)).Adj i.castSucc (Fin.last n) := by
    change _ ↔ link (appendCode n x t) i n = true
    rw [column_last hx, a _ i.isLt]
    simp [f, i.isLt, u, fixLast]
  refine ⟨t, ht, ⟨⟨u, ?_⟩⟩⟩
  intro i j
  change G.Adj (u i) (u j) ↔ _
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · simp
  · rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (G := graph _ _)]
    exact last _
  · exact last _
  · rename_i i j
    change _ ↔ link (appendCode n x t) i j = true
    rw [column_old hx]
    simpa [u, fixLast, graph] using e.map_adj_iff (v := i) (w := j)

end Ehb

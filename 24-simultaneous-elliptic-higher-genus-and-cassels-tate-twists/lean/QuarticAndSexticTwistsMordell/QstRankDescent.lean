module

public import QuarticAndSexticTwistsMordell.QstRankPoints

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

noncomputable def rankComb (m n l : ℤ) : (sCurve 113).Point :=
  m • rankP + n • rankQ + l • rankR

lemma rankSplit (m n l : ℤ) :
    rankComb m n l = rankComb (m / 2) (n / 2) (l / 2) +
      rankComb (m / 2) (n / 2) (l / 2) + rankComb (m % 2) (n % 2) (l % 2) := by
  have h (i : ℤ) (P : (sCurve 113).Point) :
      i • P = (i / 2) • P + (i / 2) • P + (i % 2) • P := by
    rw [← add_zsmul, ← add_zsmul, show i / 2 + i / 2 + i % 2 = i by omega]
  unfold rankComb
  rw [h m rankP, h n rankQ, h l rankR]
  abel

lemma rankParity (m n l : ℤ) (he : rankComb m n l = 0) :
    m % 2 = 0 ∧ n % 2 = 0 ∧ l % 2 = 0 := by
  rw [rankSplit] at he
  let T := -rankComb (m / 2) (n / 2) (l / 2)
  have hh : T + T = rankComb (m % 2) (n % 2) (l % 2) := by
    rw [eq_neg_of_add_eq_zero_right he, neg_add]
  have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
  have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
  have hl : l % 2 = 0 ∨ l % 2 = 1 := by omega
  rcases hm with hm | hm <;> rcases hn with hn | hn <;> rcases hl with hl | hl
  · exact ⟨hm, hn, hl⟩
  all_goals
    simp [rankComb, hm, hn, hl] at hh
    first
    | exact (rankNotP T hh).elim
    | exact (rankNotQ T hh).elim
    | exact (rankNotR T hh).elim
    | exact (rankNotPQ T hh).elim
    | exact (rankNotPR T hh).elim
    | exact (rankNotQR T hh).elim
    | exact (rankNotPQR T hh).elim

lemma rankDescentAux (B : ℕ) (m n l : ℤ) (hsize : m.natAbs + n.natAbs + l.natAbs ≤ B)
    (he : rankComb m n l = 0) : m = 0 ∧ n = 0 ∧ l = 0 := by
  induction B generalizing m n l with
  | zero => omega
  | succ B ih =>
    obtain ⟨hm, hn, hl⟩ := rankParity m n l he
    rw [rankSplit, hm, hn, hl] at he
    have h0 : rankComb 0 0 0 = 0 := by simp [rankComb]
    rw [h0, add_zero] at he
    have hsize' : (m / 2).natAbs + (n / 2).natAbs + (l / 2).natAbs ≤ B := by omega
    obtain ⟨hm', hn', hl'⟩ := ih _ _ _ hsize' (rankNoTwo _ he)
    omega

theorem rankDescent (m n l : ℤ) (he : m • rankP + n • rankQ + l • rankR = 0) :
    m = 0 ∧ n = 0 ∧ l = 0 := rankDescentAux _ m n l le_rfl he

theorem rankIndependent : LinearIndependent ℤ ![rankP, rankQ, rankR] := by
  rw [Fintype.linearIndependent_iff]
  intro f h i
  rw [Fin.sum_univ_three] at h
  obtain ⟨h0, h1, h2⟩ := rankDescent (f 0) (f 1) (f 2) h
  fin_cases i <;> assumption

theorem rankAtLeastThree : 3 ≤ Module.rank ℤ (sCurve 113).Point := by
  simpa using rankIndependent.cardinal_le_rank

end QuarticAndSexticTwistsMordell


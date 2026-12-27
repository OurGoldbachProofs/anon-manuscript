import BergeFulkersonAndCubicMatchingSystems.BfmOrientedRows

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Flower

/-! In a disordered star the two visits omitting the same edge turn in
opposite directions. Four such stars give a signed seven-step cycle. -/

theorem firstZero {a b : Dir} (h : Legal (.z, a, b)) :
    a = turn b ∧ b ≠ .z := by
  revert h
  unfold Legal One
  cases a <;> cases b <;> decide

theorem secondZero {a b : Dir} (h : Legal (a, .z, b)) :
    a = turn b ∧ b ≠ .z := by
  revert h
  unfold Legal One
  cases a <;> cases b <;> decide

theorem thirdZero {a b : Dir} (h : Legal (a, b, .z)) : a = turn b := by
  revert h
  unfold Legal One
  cases a <;> cases b <;> decide

theorem turnsDiffer {a b : Dir} (ha : a ≠ .z) (hb : b ≠ .z) (h : a ≠ b) : a = turn b := by
  revert ha hb h
  cases a <;> cases b <;> decide

theorem firstDisorder {a b c d : Dir} (ha : Legal (.z, a, b)) (hc : Legal (.z, c, d))
    (hd : (Dir.z, a, b) ≠ (.z, c, d)) : b = turn d := by
  obtain ⟨rfl, hb⟩ := firstZero ha
  obtain ⟨rfl, he⟩ := firstZero hc
  exact turnsDiffer hb he (by intro hh; rw [hh] at hd; exact hd rfl)

theorem secondDisorder {a b c d : Dir} (ha : Legal (a, .z, b)) (hc : Legal (c, .z, d))
    (hd : (a, Dir.z, b) ≠ (c, .z, d)) : a = turn c ∧ b = turn d := by
  obtain ⟨rfl, hb⟩ := secondZero ha
  obtain ⟨rfl, he⟩ := secondZero hc
  have h := turnsDiffer hb he (by intro hh; rw [hh] at hd; exact hd rfl)
  exact ⟨congrArg turn h, h⟩

theorem cancelTurn {a b : Dir} (h : turn a = turn b) : a = b := by
  have hh := congrArg turn h
  rwa [turnInvolutive, turnInvolutive] at hh

theorem oddChain {a b c d e u g : Dir}
    (hn : b ≠ .z) (h₁ : a = turn b) (h₂ : b = turn c)
    (h₃ : c = turn d) (h₄ : d = e) (h₅ : e = turn u)
    (h₆ : u = g) (h₇ : g = turn a) : False := by
  rw [h₃, h₄, h₅, h₆, h₇, h₁, turnInvolutive, turnInvolutive] at h₂
  cases b <;> contradiction

def visit (d : Fin 15 → Dir) : Fin 10 → Star Dir := atVertex Maz.ps Maz.pl d

/-- The obstruction uses only the four vertices in the closed
neighbourhood of vertex 1 and four of the six rows. -/
theorem incompatible (p q r s : Fin 15 → Dir)
    (hp : omitted p = Maz.pTable 0) (hq : omitted q = Maz.pTable 1)
    (hr : omitted r = Maz.pTable 3) (hs : omitted s = Maz.pTable 4)
    (lp : ∀ v, Legal (visit p v)) (lq : ∀ v, Legal (visit q v))
    (lr : ∀ v, Legal (visit r v)) (ls : ∀ v, Legal (visit s v))
    (h₁ : visit p 1 ≠ visit q 1) (h₆ : visit q 6 ≠ visit r 6)
    (h₀ : visit r 0 ≠ visit s 0) (h₂ : visit s 2 ≠ visit p 2) : False := by
  have p1 : Legal (turn (p 0), p 1, p 11) := lp 1
  have q1 : Legal (turn (q 0), q 1, q 11) := lq 1
  change (turn (p 0), p 1, p 11) ≠ (turn (q 0), q 1, q 11) at h₁
  rw [zeroOfOmitted hp 0 (by decide)] at p1 h₁
  rw [zeroOfOmitted hq 0 (by decide)] at q1 h₁
  have q6 : Legal (q 6, turn (q 9), turn (q 11)) := lq 6
  have r6 : Legal (r 6, turn (r 9), turn (r 11)) := lr 6
  change (q 6, turn (q 9), turn (q 11)) ≠ (r 6, turn (r 9), turn (r 11)) at h₆
  rw [zeroOfOmitted hq 9 (by decide)] at q6 h₆
  rw [zeroOfOmitted hr 9 (by decide)] at r6 h₆
  have r1 : Legal (turn (r 0), r 1, r 11) := lr 1
  rw [zeroOfOmitted hr 1 (by decide)] at r1
  have r0 : Legal (r 0, turn (r 4), r 10) := lr 0
  have s0 : Legal (s 0, turn (s 4), s 10) := ls 0
  change (r 0, turn (r 4), r 10) ≠ (s 0, turn (s 4), s 10) at h₀
  rw [zeroOfOmitted hr 4 (by decide)] at r0 h₀
  rw [zeroOfOmitted hs 4 (by decide)] at s0 h₀
  have s1 : Legal (turn (s 0), s 1, s 11) := ls 1
  rw [zeroOfOmitted hs 11 (by decide)] at s1
  have s2 : Legal (turn (s 1), s 2, s 12) := ls 2
  have p2 : Legal (turn (p 1), p 2, p 12) := lp 2
  change (turn (s 1), s 2, s 12) ≠ (turn (p 1), p 2, p 12) at h₂
  rw [zeroOfOmitted hs 2 (by decide)] at s2 h₂
  rw [zeroOfOmitted hp 2 (by decide)] at p2 h₂
  exact oddChain (firstZero p1).2 (firstZero p1).1 (firstDisorder p1 q1 h₁)
    (cancelTurn (secondDisorder q6 r6 h₆).2) (cancelTurn (secondZero r1).1).symm
    (secondDisorder r0 s0 h₀).1 (cancelTurn (thirdZero s1))
    (cancelTurn (secondDisorder s2 p2 h₂).1)

end Bfm.Flower

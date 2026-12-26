import GraphMatroidZenithCore.LatinSeries

/-! Finite labelled expansions and the estimates preserved under products.
The indices count pairs, unpaired determinants and errors, respectively. -/

noncomputable section
namespace GraphMatroidZenith
open Finset

variable {p k m s t e : ℕ} [Fact p.Prime]
local notation "I" => LatinIndex p k m

def latinCharge (a : I) (g : LongRot p k) (b : Fin k) (D : LatinBoard I) :=
  ∑ i ∈ (latinRowsStill m g.1).erase a, D (i,Sum.inl (b,0))

theorem latinCharge_add (a : I) (g : LongRot p k) (b : Fin k) (D E : LatinBoard I) :
    latinCharge a g b (D+E) = latinCharge a g b D + latinCharge a g b E := by
  simp [latinCharge,sum_add_distrib]

def latinFullCost (m s t e : ℕ) := 4*s + (if m = 1 then t else 2*t) + 2*e

structure LatinExpansion (a : I) (s t e : ℕ) (P : LatinVars I ℤ) where
  X : Type
  [inst : Fintype X]
  board : X → LatinBoard I
  weight : X → ℤ
  act : LongRot p k → X → X
  zero : ∀ x, act 0 x = x
  add : ∀ g h x, act (g+h) x = act g (act h x)
  renamed : ∀ g x, board (act g x) = latinRename (latinMove m g.1) (latinMove m g.2) (board x)
  invariant : ∀ g x, weight (act g x) = weight x
  agrees : LatinAgrees P (latinSeries board weight)
  ordinary : ∀ x, (p : ℤ)^(3*s+t+2*e) ∣ weight x
  moving : ∀ x g, act g x = x → (∀ i, g.1 i ≠ 0) →
    ∀ C, LatinRegular m C → LatinFixed g C → (∀ u, board x u + C u ≤ 1) →
      (p : ℤ)^(latinFullCost m s t e) ∣ weight x
  charged : ∀ x g, act g x = x → ∀ b, g.2 b ≠ 0 →
    (p : ℤ)^(2*s+t+e+latinCharge a g b (board x)) ∣ (p : ℤ)^t * weight x

attribute [instance] LatinExpansion.inst

variable {a : LatinIndex p k m} {P Q : LatinVars (LatinIndex p k m) ℤ}

def latinEmptyExpansion (a : I) : LatinExpansion a 0 0 0 1 where
  X := Unit
  board _ := 0
  weight _ := 1
  act _ x := x
  zero _ := rfl
  add _ _ _ := rfl
  renamed _ _ := by ext ⟨i,j⟩; simp [latinRename_apply]
  invariant _ _ := rfl
  agrees := by
    intro D _
    simp [latinSeries]
  ordinary _ := by simp
  moving _ _ _ _ _ _ _ _ := by simp [latinFullCost]
  charged _ _ _ _ _ := by simp [latinCharge]

def LatinExpansion.mul {u v w : ℕ} (L : LatinExpansion a s t e P)
    (M : LatinExpansion a u v w Q) : LatinExpansion a (s+u) (t+v) (e+w) (P*Q) where
  X := L.X × M.X
  board x := L.board x.1 + M.board x.2
  weight x := L.weight x.1 * M.weight x.2
  act g x := (L.act g x.1,M.act g x.2)
  zero x := Prod.ext (L.zero x.1) (M.zero x.2)
  add g h x := Prod.ext (L.add g h x.1) (M.add g h x.2)
  renamed g x := by
    rw [L.renamed,M.renamed]
    ext ⟨i,j⟩
    simp only [latinRename_apply,Finsupp.add_apply]
  invariant g x := by rw [L.invariant,M.invariant]
  agrees := by
    have h := L.agrees.mul M.agrees
    rw [latinSeries_mul] at h
    exact h
  ordinary x := by
    rw [show 3*(s+u)+(t+v)+2*(e+w) = (3*s+t+2*e)+(3*u+v+2*w) by omega,pow_add]
    exact mul_dvd_mul (L.ordinary _) (M.ordinary _)
  moving x g hx hg C hc hf hd := by
    rw [show latinFullCost m (s+u) (t+v) (e+w) =
      latinFullCost m s t e + latinFullCost m u v w by
        unfold latinFullCost; split <;> omega,pow_add]
    simp only [Finsupp.add_apply] at hd
    exact mul_dvd_mul
      (L.moving x.1 g (Prod.mk.inj hx).1 hg C hc hf (fun i => by specialize hd i; omega))
      (M.moving x.2 g (Prod.mk.inj hx).2 hg C hc hf (fun i => by specialize hd i; omega))
  charged x g hx b hb := by
    rw [latinCharge_add,show 2*(s+u)+(t+v)+(e+w) +
        (latinCharge a g b (L.board x.1)+latinCharge a g b (M.board x.2)) =
      (2*s+t+e+latinCharge a g b (L.board x.1))+(2*u+v+w+latinCharge a g b (M.board x.2))
      by omega,pow_add,pow_add _ t v]
    convert mul_dvd_mul (L.charged x.1 g (Prod.mk.inj hx).1 b hb)
      (M.charged x.2 g (Prod.mk.inj hx).2 b hb) using 1
    ring

def LatinExpansion.pow (L : LatinExpansion a s t e P) (j : ℕ) :
    LatinExpansion a (j*s) (j*t) (j*e) (P^j) := by
  induction j with
  | zero => simp only [Nat.zero_mul,pow_zero]; exact latinEmptyExpansion a
  | succ j ih =>
    rw [Nat.succ_mul,Nat.succ_mul,Nat.succ_mul,pow_succ]
    exact ih.mul L

end GraphMatroidZenith

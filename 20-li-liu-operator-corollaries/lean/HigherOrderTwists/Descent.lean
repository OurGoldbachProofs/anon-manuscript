import Mathlib.Data.Nat.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherOrderTwists

/-- c,d are the two isogeny dimensions. u,v are the kernel dimensions,
t the full torsion dimension, f the full Selmer dimension, 2b the pairing rank. -/
def CasselsTate (c d u v t f b : ℕ) : Prop :=
  t ≤ u+v ∧ u+v ≤ c+t ∧ 2*b ≤ d ∧ c+d+t = f+u+v+2*b

def Kummer (f t rank sha kernelSha : ℕ) : Prop :=
  f = t+rank+sha ∧ kernelSha ≤ sha

def FiniteShaParity (sha : ℕ) : Prop := ∃ j : ℕ, sha = 2*j
def SignLaw (f t : ℕ) (negative : Prop) : Prop := negative ↔ (f-t)%2=1

theorem minimal_rank {c d u v t f b r rank sha a : ℕ}
    (ct : CasselsTate c d u v t f b) (ku : Kummer f t rank sha a)
    (hr : r ≤ 1) (h : c+d = u+v+r) (par : r=1 → FiniteShaParity sha) :
    f=t+r ∧ b=0 ∧ rank=r ∧ sha=0 ∧ a=0 := by
  unfold CasselsTate at ct
  unfold Kummer at ku
  by_cases h1 : r=1
  · obtain ⟨j,hj⟩ := par h1
    omega
  · omega

theorem root_parity {c d u v t f b : ℕ} {negative : Prop}
    (ct : CasselsTate c d u v t f b) (floor : t ≤ f) (s : SignLaw f t negative) :
    negative ↔ (c+d+u+v)%2=1 := by
  unfold CasselsTate at ct
  unfold SignLaw at s
  rw [s]
  omega

theorem ratio_wall {c d u v t f b : ℕ}
    (ct : CasselsTate c d u v t f b) (h : u+v+2 ≤ c) : t+2 ≤ f := by
  unfold CasselsTate at ct
  omega

theorem exact_test {c d u v t f b r : ℕ} (ct : CasselsTate c d u v t f b) :
    f=t+r ↔ c+d=u+v+2*b+r := by
  unfold CasselsTate at ct
  omega

theorem two_layers {c d u v t f b rank sha a t₂ f₂ s₂ a₂ r : ℕ}
    (ct : CasselsTate c d u v t f b)
    (k : Kummer f t rank sha a) (k₂ : Kummer f₂ t₂ rank s₂ a₂)
    (hr : r ≤ 1) (par : r=1 → FiniteShaParity sha) :
    (c+d=u+v+2*b+r ∧ f₂=t₂+r) ↔ rank=r ∧ sha=0 ∧ s₂=0 := by
  rw [← exact_test ct]
  unfold Kummer at *
  by_cases h : r=1
  · obtain ⟨i,hi⟩ := par h
    omega
  · omega

theorem moving_criterion {c d U C L r : ℕ} {tau : ℤ}
    (loc : d + L = U + C) (ratio : (c:ℤ)-d=tau) :
    c+d=r ↔ 2*((U:ℤ)+C-L)+tau=r := by omega

theorem even_CM_rank (rank n : ℕ) (hr : rank=2*n) : rank ≠ 1 := by omega

end HigherOrderTwists

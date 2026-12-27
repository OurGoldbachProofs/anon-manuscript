import HigherOrderTwists.Window
import HigherOrderTwists.Place
import HigherOrderTwists.Split

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherOrderTwists

variable {P T : Type}

def RankResult (rank sha kernelSha : P → ℕ) (r : ℕ) (negative : P → Prop) (p : P) :=
  rank p=r ∧ sha p=0 ∧ kernelSha p=0 ∧ (negative p ↔ r=1)

/-- Frobenius labels specify the two dimensions individually. -/
theorem labelled_window {norm : P → ℕ} {X r u v : ℕ}
    {rank sha kernelSha c d torsion full pairing : P → ℕ} {negative : P → Prop}
    (cls : T → P → Prop) (m : T → ℕ × ℕ)
    (hr : r ≤ 1) (attain : ∃ t, (m t).1+(m t).2=u+v+r)
    (primes : ∀ t, ShortIdealWindow norm (cls t) X)
    (loc : ∀ t p, cls t p → (c p,d p)=m t)
    (ct : ∀ p, CasselsTate (c p) (d p) u v (torsion p) (full p) (pairing p))
    (ku : ∀ p, Kummer (full p) (torsion p) (rank p) (sha p) (kernelSha p))
    (par : r=1 → ∀ p, FiniteShaParity (sha p))
    (sgn : ∀ p, SignLaw (full p) (torsion p) (negative p)) :
    ShortIdealWindow norm (RankResult rank sha kernelSha r negative) X := by
  obtain ⟨t,ht⟩ := attain
  apply compatible (primes t)
  intro p hp
  rw [← loc t p hp] at ht
  obtain ⟨eq,_,rh,sh,kh⟩ := minimal_rank (ct p) (ku p) hr ht (fun h => par h p)
  refine ⟨rh,sh,kh,?_⟩
  have sign := sgn p
  unfold SignLaw at sign
  rw [sign,eq]
  omega

theorem fixed_kernel {norm : P → ℕ} {X r a b : ℕ}
    {rank sha kernelSha c d torsion full pairing : P → ℕ} {negative : P → Prop}
    (cls : ℕ → ℕ → P → Prop) (m : ℕ → ℕ → ℕ × ℕ)
    (hr : r ≤ 1) (chart : Chart a b m) (old : a-1+(b-1) ≤ r)
    (primes : ∀ i j, i ≤ 1 → j ≤ 1 → ShortIdealWindow norm (cls i j) X)
    (loc : ∀ i j p, cls i j p → (c p,d p)=m i j)
    (ct : ∀ p, CasselsTate (c p) (d p) 0 0 (torsion p) (full p) (pairing p))
    (ku : ∀ p, Kummer (full p) (torsion p) (rank p) (sha p) (kernelSha p))
    (par : r=1 → ∀ p, FiniteShaParity (sha p))
    (sgn : ∀ p, SignLaw (full p) (torsion p) (negative p)) :
    ShortIdealWindow norm (RankResult rank sha kernelSha r negative) X := by
  obtain ⟨i,j,hi,hj,e⟩ := (old_iff chart hr).mpr old
  exact labelled_window (fun _ : Unit => cls i j) (fun _ => m i j) hr
    ⟨(),by simpa using e⟩ (fun _ => primes i j hi hj) (fun _ => loc i j) ct ku par sgn

theorem split_genus {norm : P → ℕ} {X r g c s rankMap : ℕ}
    {rank sha torsionSha full : P → ℕ} {negative : P → Prop}
    (cls : P → Prop) (hr : r ≤ 1) (h : rankMap+r = 2*g*(s+c))
    (primes : ShortIdealWindow norm cls X)
    (loc : ∀ p, cls p → full p + rankMap = 2*g + 2*g*(s+c))
    (ku : ∀ p, Kummer (full p) (2*g) (rank p) (sha p) (torsionSha p))
    (par : r=1 → ∀ p, FiniteShaParity (sha p))
    (sgn : ∀ p, SignLaw (full p) (2*g) (negative p)) :
    ShortIdealWindow norm (RankResult rank sha torsionSha r negative) X := by
  apply compatible primes
  intro p hp
  have a := loc p hp
  have b := ku p
  have q := sgn p
  unfold SignLaw at q
  unfold Kummer at b
  unfold RankResult
  rw [q]
  by_cases e : r = 1
  · obtain ⟨_,eq⟩ := par e p
    omega
  · omega

end HigherOrderTwists

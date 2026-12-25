import Mathlib

namespace AffineShiftedStrip
open Polynomial Finset
open scoped Classical
noncomputable section
variable {K : Type*} [Field K]

def pairCount (S T : Finset K[X]) (h c : K[X]) (Λ : K[X] → ℝ) : ℝ :=
  ∑ A ∈ S, ∑ B ∈ T, if h ∣ B-c*A then Λ A * Λ B else 0

theorem smallCongruence {h B C : K[X]} (hb : B.natDegree < h.natDegree)
    (hc : C.natDegree < h.natDegree) : h ∣ B-C ↔ B = C := by
  constructor
  · intro hdiv
    by_contra hn
    exact not_le.mpr (lt_of_le_of_lt (natDegree_sub_le B C) (max_lt hb hc))
      (natDegree_le_of_dvd hdiv (sub_ne_zero.mpr hn))
  · intro he; rw [he, sub_self]; exact dvd_zero _

theorem shortDiagonal (S : Finset K[X]) (h : K[X]) (Λ : K[X] → ℝ)
    (hs : ∀ A ∈ S, A.natDegree < h.natDegree) :
    pairCount S S h 1 Λ = ∑ A ∈ S, (Λ A)^2 := by
  refine sum_congr rfl fun A hA => ?_
  rw [sum_eq_single_of_mem A hA]
  · simp [sq]
  intro B hB hne
  rw [one_mul, ite_eq_right (mt (smallCongruence (hs B hB) (hs A hA)).mp hne)]

theorem noPair (S T : Finset K[X]) (h c : K[X]) (Λ : K[X] → ℝ)
    (hs : ∀ A ∈ S, (c*A).natDegree < h.natDegree)
    (ht : ∀ B ∈ T, B.natDegree < h.natDegree)
    (hne : ∀ A ∈ S, ∀ B ∈ T, B.natDegree ≠ (c*A).natDegree) :
    pairCount S T h c Λ = 0 := by
  refine sum_eq_zero fun A ha => sum_eq_zero fun B hb => ?_
  exact ite_eq_right (fun p => hne A ha B hb
    (congrArg natDegree ((smallCongruence (ht B hb) (hs A ha)).mp p)))

theorem primePowerRigidity {P A : K[X]} (hp : Prime P) (hm : P.Monic)
    (hg : 0 < P.natDegree) (ha : A.Monic) (hd : A.natDegree = P.natDegree)
    (power : ∃ Q : K[X], Prime Q ∧ Q.Monic ∧ ∃ j : ℕ, P*A = Q^j) : A = P := by
  obtain ⟨Q,hq,mq,j,hj⟩ := power
  have dvd : P ∣ Q := hp.dvd_of_dvd_pow (hj ▸ dvd_mul_right P A : P ∣ Q^j)
  have eq := eq_of_monic_of_associated hm mq (hp.irreducible.associated_of_dvd hq.irreducible dvd)
  subst Q
  have h := congrArg natDegree hj
  rw [natDegree_mul hp.ne_zero ha.ne_zero, hd, natDegree_pow] at h
  have : j = 2 := Nat.eq_of_mul_eq_mul_right hg (by linarith)
  rw [this, sq] at hj
  exact mul_left_cancel₀ hp.ne_zero hj

/-- S and T may already be restricted to the residues prime to h. -/
theorem resonance (S T : Finset K[X]) (h P : K[X]) (Λ : K[X] → ℝ)
    (hp : Prime P) (hm : P.Monic) (hg : 0 < P.natDegree)
    (hshort : 3*P.natDegree < h.natDegree)
    (hs : ∀ A ∈ S, A.Monic ∧ A.natDegree = P.natDegree)
    (ht : ∀ B ∈ T, B.Monic ∧ B.natDegree = 2*P.natDegree)
    (hP : P ∈ S) (hPP : P^2 ∈ T)
    (power : ∀ B ∈ T, Λ B ≠ 0 → ∃ Q : K[X], Prime Q ∧ Q.Monic ∧ ∃ j : ℕ, B = Q^j)
    (w : Λ P = P.natDegree) (ww : Λ (P^2) = P.natDegree) :
    pairCount S T h P Λ = (P.natDegree:ℝ)^2 ∧
      pairCount T S h P Λ = 0 ∧ pairCount S T h 1 Λ = 0 := by
  have dS (A) (ha : A ∈ S) := (hs A ha).2
  have dT (B) (hb : B ∈ T) := (ht B hb).2
  have dPS (A) (ha : A ∈ S) : (P*A).natDegree = 2*P.natDegree := by
    rw [natDegree_mul hp.ne_zero (hs A ha).1.ne_zero, dS A ha]; omega
  have dPT (B) (hb : B ∈ T) : (P*B).natDegree = 3*P.natDegree := by
    rw [natDegree_mul hp.ne_zero (ht B hb).1.ne_zero, dT B hb]; omega
  have t (B) (hb : B ∈ T) : B.natDegree < h.natDegree := by rw [dT B hb]; omega
  have s (A) (ha : A ∈ S) : (P*A).natDegree < h.natDegree := by rw [dPS A ha]; omega
  refine ⟨?_,noPair T S h P Λ (fun B hb => by rw [dPT B hb]; omega)
    (fun A ha => by rw [dS A ha]; omega) (fun B hb A ha => by rw [dPT B hb,dS A ha]; omega),
    noPair S T h 1 Λ (fun A ha => by rw [one_mul,dS A ha]; omega) t
      (fun A ha B hb => by rw [one_mul,dS A ha,dT B hb]; omega)⟩
  unfold pairCount
  rw [sum_eq_single_of_mem P hP]
  · rw [sum_eq_single_of_mem _ hPP]
    · rw [w,ww,sq,sq,sub_self,ite_eq_left (dvd_zero _)]
    intro B hb ne
    rw [ite_eq_right (fun p => ne (((smallCongruence (t B hb) (s P hP)).mp p).trans (sq P).symm))]
  intro A ha ne
  refine sum_eq_zero fun B hb => ?_
  split
  next hdiv =>
    have e := (smallCongruence (t B hb) (s A ha)).mp hdiv
    subst B
    by_cases hw : Λ (P*A) = 0
    · rw [hw, mul_zero]
    exact (ne (primePowerRigidity hp hm hg (hs A ha).1 (dS A ha) (power _ hb hw))).elim
  rfl

end
end AffineShiftedStrip

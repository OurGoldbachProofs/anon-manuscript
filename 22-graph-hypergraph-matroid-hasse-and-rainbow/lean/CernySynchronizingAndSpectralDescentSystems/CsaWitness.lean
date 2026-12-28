import CernySynchronizingAndSpectralDescentSystems.CsaFactors
import CernySynchronizingAndSpectralDescentSystems.CsaAnnulus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CernySynchronizingAndSpectralDescentSystems

theorem three_coordinates (K : Type) [Field K] :
    sumThree (defectThree K splitF) =
      fun x => if x = 0 then -2 else if x = 1 then 0 else 2 := by
  funext x
  fin_cases x <;>
    norm_num [sumThree,pushThree,splitA,splitG,splitF,recurrent,defectThree]

set_option maxHeartbeats 1200000 in
theorem five_coordinates :
    twinOmega = fun x => if x = 0 then 4 else if x = 2 then -4 else 0 := by
  funext x
  fin_cases x <;> norm_num [twinOmega,Finset.sum_range_succ,twinTerm,
    Function.iterate_succ_apply',beltT,beltF,beltU,beltC]

theorem five_minimal {Q : Type} [Fintype Q] (C D : Finset Q) (z : Q)
    (hC : 2 ≤ C.card) (hD : 2 ≤ D.card) (hd : Disjoint C D)
    (hc : z ∉ C) (he : z ∉ D) : 5 ≤ Fintype.card Q := by
  classical
  have hz : z ∉ C ∪ D := by simp [hc,he]
  have h := Finset.card_le_univ (insert z (C ∪ D))
  rw [Finset.card_insert_of_notMem hz,Finset.card_union_of_disjoint hd] at h
  omega

variable {P J L : Type} [CommGroup P] [Fintype P] [DecidableEq P] [Group J] [DecidableEq J]

def spike (z x : P) : ℤ := if x = z then 1 else 0

theorem impulse (z : P) (f : P → ℤ) (y : P) :
    conv (spike z) f y = f (z⁻¹*y) := by
  simp [conv,spike,ite_mul]

theorem opposite_rows (a b : Bool → P → ℤ) (z : P)
    (h0 : a false = spike 1 - spike z) (h1 : a true = 0)
    (k1 : b true = spike z - spike 1) (y : P) :
    minor a b y = (spike z y - spike 1 y) - (spike z (z⁻¹*y) - spike 1 (z⁻¹*y)) := by
  rw [minor,h0,h1]
  have hz : conv (0 : P → ℤ) (b false) y = 0 := by simp [conv]
  rw [hz,sub_zero]
  have sub : conv (spike 1 - spike z) (b true) y =
      conv (spike 1) (b true) y - conv (spike z) (b true) y := by
    simp only [conv,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  rw [sub,impulse,impulse,k1,inv_one,one_mul]
  rfl

theorem projected_minor_ne (π : P →* J) (a b : Bool → P → ℤ) (z : P) (hne : π z ≠ 1)
    (h0 : a false = spike 1 - spike z) (h1 : a true = 0)
    (k1 : b true = spike z - spike 1) : projected π (minor a b) 1 ≠ 0 := by
  have neg (y : P) (hy : π y = 1) : minor a b y ≤ -spike 1 y := by
    have hyz : y ≠ z := fun h => hne (h ▸ hy)
    have he : z⁻¹*y ≠ 1 := fun h => hyz (by simpa using (inv_mul_eq_iff_eq_mul.mp h))
    rw [opposite_rows a b z h0 h1 k1]
    simp only [spike,hyz,he,↓reduceIte]
    split <;> split <;> decide
  apply ne_of_lt
  apply Finset.sum_neg'
  · intro y _
    split
    next hy =>
      apply (neg y hy).trans
      simp only [spike]
      split <;> decide
    next => exact le_rfl
  · refine ⟨1,Finset.mem_univ _,?_⟩
    rw [ite_eq_left (map_one π)]
    exact (neg 1 (map_one π)).trans_lt (by simp [spike])

end CernySynchronizingAndSpectralDescentSystems

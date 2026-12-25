import AffineShiftedStrip.CharacterAverage

namespace AffineShiftedStrip.Binary
open Polynomial Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {h P : RingPoly} {i k : ℕ}

theorem powered_rigid (hm : P.Monic) (hp : Prime P) (hk : 0 < k)
    {A : RingPoly} (ha : A.Monic) (hd : A.natDegree = i*P.natDegree)
    (nonzero : mangoldt (P^k*A) ≠ 0) : A = P^i := by
  unfold mangoldt at nonzero
  split at nonzero
  next he =>
    obtain ⟨Q,mq,pq,j,_,eq⟩ := he
    have dv := dvd_mul_of_dvd_left (dvd_pow_self P hk.ne') A
    rw [eq] at dv
    have e := eq_of_monic_of_associated hm mq
      (hp.irreducible.associated_of_dvd pq.irreducible (hp.dvd_of_dvd_pow dv))
    subst Q
    have d := congrArg natDegree eq
    rw [natDegree_mul (pow_ne_zero k hp.ne_zero) ha.ne_zero,hd,natDegree_pow,natDegree_pow,
      ← add_mul] at d
    have dj := Nat.eq_of_mul_eq_mul_right hp.irreducible.natDegree_pos d
    rw [← dj,pow_add] at eq
    exact mul_left_cancel₀ (pow_ne_zero k hp.ne_zero) eq
  contradiction

theorem powers (hm : P.Monic) (hp : Prime P) (hn : ¬P ∣ h) (hi : 0 < i) (hk : 0 < k)
    (short : (k+(k+i))*P.natDegree < h.natDegree) :
    let m := i*P.natDegree
    let n := (k+i)*P.natDegree
    Pmn h (P^k) m n = (P.natDegree:ℝ)^2 ∧ Pmn h (P^k) n m = 0 ∧ Pmn h 1 m n = 0 := by
  let m := i*P.natDegree
  let n := (k+i)*P.natDegree
  have hn' : k*P.natDegree+n < h.natDegree := by rwa [add_mul] at short
  have he : k*P.natDegree+m = n := (add_mul k i P.natDegree).symm
  have pos := Nat.mul_pos hk hp.irreducible.natDegree_pos
  have co := hp.irreducible.coprime_iff_not_dvd.mpr hn
  have mem (j : ℕ) : P^j ∈ unitsLayer h (j*P.natDegree) :=
    (layerSpec _ _ _).mpr ⟨⟨hm.pow _,natDegree_pow _ _⟩,co.pow_left⟩
  have deg {j : ℕ} {A} (ha : A ∈ unitsLayer h j) := ((layerSpec _ _ _).mp ha).1
  have mul {j : ℕ} {A} (ha : A ∈ unitsLayer h j) : (P^k*A).natDegree = k*P.natDegree+j := by
    rw [natDegree_mul (pow_ne_zero k hp.ne_zero) (deg ha).1.ne_zero,natDegree_pow,(deg ha).2]
  change Pmn _ _ m n = _ ∧ Pmn _ _ n m = _ ∧ Pmn _ _ m n = _
  refine ⟨?_,noPair _ _ _ _ _ (fun _ hA => by rw [mul hA]; exact hn')
    (fun _ hB => by rw [(deg hB).2]; omega)
    (fun _ hA _ hB => by rw [mul hA,(deg hB).2]; omega),
    noPair _ _ _ _ _ (fun _ hA => by rw [one_mul,(deg hA).2]; omega)
    (fun _ hB => by rw [(deg hB).2]; omega)
    (fun _ hA _ hB => by rw [one_mul,(deg hA).2,(deg hB).2]; omega)⟩
  have exactPair {A B} (hA : A ∈ unitsLayer h m) (hB : B ∈ unitsLayer h n) :
      h ∣ B-P^k*A ↔ B = P^k*A :=
    smallCongruence (by rw [(deg hB).2]; omega) (by rw [mul hA]; omega)
  unfold Pmn pairCount
  rw [sum_eq_single_of_mem _ (mem i)]
  · rw [sum_eq_single_of_mem _ (mem (k+i))]
    · rw [(exactPair (mem i) (mem (k+i))),ite_eq_left (pow_add P k i),
        baseValue hm hp hi,baseValue hm hp (by omega),sq]
    intro B hb ne
    exact ite_eq_right fun e => ne (((exactPair (mem i) hb).mp e).trans (pow_add P k i).symm)
  intro A ha ne
  refine sum_eq_zero fun B hb => ?_
  split
  next e =>
    rw [(exactPair ha hb).mp e]
    have z : mangoldt (P^k*A) = 0 := by
      by_contra b
      exact ne (powered_rigid hm hp hk (deg ha).1 (deg ha).2 b)
    rw [z,mul_zero]
  rfl

open PrimeLayers Places ComplexConjugate in
/-- A and B on the very same two distinct layers, for all powers of the
slope in the exact range. Both character averages use the actual quotient. -/
theorem character_gap (hh : h.Monic) [Fintype (AdjoinRoot h)]
    [Fintype (MulChar (AdjoinRoot h) ℂ)] (hm : P.Monic) (hp : Prime P)
    (hn : ¬P ∣ h) (hi : 0 < i) (hk : 0 < k)
    (short : (k+(k+i))*P.natDegree < h.natDegree) :
    let m := i*P.natDegree
    let n := (k+i)*P.natDegree
    (∑ χ ∈ (univ : Finset (MulChar (AdjoinRoot h) ℂ)).erase 1,
      S m χ * conj (S n χ)) / (totient h:ℂ) -
    (∑ χ : MulChar (AdjoinRoot h) ℂ, (1 - ((χ (AdjoinRoot.mk h (P^k))).re:ℂ)) *
      S m χ * conj (S n χ)) / (totient h:ℂ) =
      (P.natDegree:ℂ)^2/2-(mass h m:ℂ)*mass h n/totient h := by
  obtain ⟨fwd,rev,id⟩ := powers hm hp hn hi hk short
  dsimp only
  rw [character_A hh,character_B hh,binary_pairs,binary_pairs,binary_pairs,fwd,rev,id]
  push_cast
  ring

end
end AffineShiftedStrip.Binary

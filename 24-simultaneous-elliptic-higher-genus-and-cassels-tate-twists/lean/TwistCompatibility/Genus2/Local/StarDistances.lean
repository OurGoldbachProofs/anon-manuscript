import TwistCompatibility.Genus2.Local.StarCharts

noncomputable section
namespace TwistCompatibility.Genus2.Local.Star

open Module LinearMap Family
local notation "𝔹" => ZMod 2

/-- Data in an extension with ramification index e and residue degree f.
Distances m are measured in that extension. For an exterior pole direction
the common distance is removed. The signs u refer to x − aᵢ before the norm.
The fifth-degree chart pads the missing leaf with distance and sign zero. -/
structure Point (I : Pairs) (n : Fin 3 → ℕ) (c : RootData) (a : 𝔹) where
  e : ℕ
  f : ℕ
  pos_e : 0 < e
  pos_f : 0 < f
  m : Fin 6 → ℕ
  u : Word
  /-- Unit bit of the norm of a uniformizer. -/
  w : 𝔹
  productVal : ∑ k, (m k : 𝔹) = 0
  productUnit : ∑ k, u k = (f : 𝔹) * a
  /-- Two positive distances require a collision. -/
  close : ∀ k j, 0 < m k → 0 < m j → k ≠ j →
    pairIndex k ∈ I ∧ pairIndex k = pairIndex j
  depth : ∀ i ∈ I, min (m (left i)) (m (right i)) ≤ e * n i
  /-- Below the separation depth the two unit parts agree. -/
  shallow : ∀ i ∈ I, min (m (left i)) (m (right i)) < e * n i → u (left i) = u (right i)
  /-- The factors in every other direction reduce to their center values. -/
  outer : ∀ i ∈ I, 0 < min (m (left i)) (m (right i)) →
    ∀ k, k ≠ left i → k ≠ right i → u k = (f : 𝔹) * c k (left i)

theorem split_weight (u : Word) (i : Fin 3) :
    ∑ k, u k = u (left i) + u (right i) +
      ∑ k, if k = left i ∨ k = right i then 0 else u k := by
  calc
    _ = ∑ k, ((if k = left i then u k else 0) + (if k = right i then u k else 0) +
        (if k = left i ∨ k = right i then 0 else u k)) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hl : k = left i
      · simp [hl,left_ne_right]
      by_cases hr : k = right i
      · simp [hr,Ne.symm (left_ne_right i)]
      simp [hl,hr]
    _ = _ := by simp [Finset.sum_add_distrib]

theorem pair_indices (i : Fin 3) : pairIndex (left i) = i ∧ pairIndex (right i) = i := by
  fin_cases i <;> decide

theorem pair_fiber (i : Fin 3) (k : Fin 6) : pairIndex k = i ↔ k = left i ∨ k = right i := by
  fin_cases i <;> fin_cases k <;> decide

namespace Point

variable {I : Pairs} {n : Fin 3 → ℕ} {c : RootData} {a : 𝔹} (P : Point I n c a)

theorem other_zero (i : Fin 3) (h : 0 < P.m (left i) ∨ 0 < P.m (right i)) (k : Fin 6)
    (hl : k ≠ left i) (hr : k ≠ right i) : P.m k = 0 := by
  by_contra! hn
  have ht := Nat.pos_of_ne_zero hn
  apply (show pairIndex k ≠ i from fun he => ((pair_fiber i k).mp he).elim hl hr)
  rcases h with h|h
  · exact (P.close k _ ht h hl).2.trans (pair_indices i).1
  · exact (P.close k _ ht h hr).2.trans (pair_indices i).2

theorem same_parity (i : Fin 3) : (P.m (left i) : 𝔹) = (P.m (right i) : 𝔹) := by
  by_cases h : 0 < P.m (left i) ∨ 0 < P.m (right i)
  · have he := P.productVal
    rw [split_weight (fun k => P.m k) i] at he
    have h0 : (∑ k, if k = left i ∨ k = right i then (0 : 𝔹) else P.m k) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      split
      · rfl
      · rename_i hk
        simp [P.other_zero i h k (not_or.mp hk).1 (not_or.mp hk).2]
    rw [h0,add_zero] at he
    exact CharTwo.add_eq_zero.mp he
  · simp at h
    rw [h.1,h.2]

theorem minimum_parity (i : Fin 3) :
    ((min (P.m (left i)) (P.m (right i)) : ℕ) : 𝔹) = P.m (left i) := by
  rcases le_total (P.m (left i)) (P.m (right i)) with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h,P.same_parity i]

theorem singleton_even {i : Fin 3} (hi : i ∉ I) : (P.m (left i) : 𝔹) = 0 := by
  by_contra hn
  have h₁ : 0 < P.m (left i) := Nat.pos_of_ne_zero fun h => hn (by rw [h,Nat.cast_zero])
  have h₂ : 0 < P.m (right i) :=
    Nat.pos_of_ne_zero fun h => hn (by rw [P.same_parity i,h,Nat.cast_zero])
  have hp := (P.close _ _ h₁ h₂ (left_ne_right i)).1
  rw [(pair_indices i).1] at hp
  exact hi hp

/-- The norm sends the two bits (v,u) to (fv, eu+wv). -/
def valWord : EvenWords :=
  ⟨fun k => (P.f : 𝔹) * P.m k, by
    rw [mem_ker]
    change (∑ k, (P.f : 𝔹) * P.m k) = 0
    rw [← Finset.mul_sum,P.productVal,mul_zero]⟩

def signs : Word := fun k => (P.e : 𝔹) * P.u k + P.w * P.m k

def coeff : Bits := fun i => (P.f : 𝔹) * P.m (left i)

theorem coeff_supported : P.coeff ∈ supported I := by
  intro i hi
  rw [coeff,P.singleton_even hi,mul_zero]

theorem valuation : cut P.valWord = combine P.coeff := by
  have h0 := P.same_parity 0
  have h1 := P.same_parity 1
  have h2 := P.same_parity 2
  rw [combine_coordinates]
  funext i
  fin_cases i <;> simp [cut,valWord,coeff,left,right] at * <;> grind

theorem sign_weight : ∑ k, P.signs k = (P.e : 𝔹) * P.f * a := by
  simp only [signs,Finset.sum_add_distrib,← Finset.mul_sum,P.productUnit,P.productVal]
  ring

theorem norm_pair (i : Fin 3) :
    P.signs (left i) + P.signs (right i) = (P.e : 𝔹) * (P.u (left i) + P.u (right i)) := by
  unfold signs
  rw [P.same_parity i]
  grind

theorem near_sign {i : Fin 3} (hi : i ∈ I) (ht : 0 < min (P.m (left i)) (P.m (right i))) :
    P.u (left i) + P.u (right i) = (P.f : 𝔹) * splitting c a i := by
  have hw := P.productUnit
  rw [split_weight P.u i] at hw
  have ho : (∑ k, if k = left i ∨ k = right i then 0 else P.u k) =
      (P.f : 𝔹) * outside c i (left i) := by
    rw [outside,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    split
    · rw [mul_zero]
    · rename_i hk
      exact P.outer i hi ht k (not_or.mp hk).1 (not_or.mp hk).2
  rw [ho] at hw
  rw [splitting,mul_add,← hw,add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem transferred (hn : ∀ i ∈ I, 0 < n i) {i : Fin 3} (hi : i ∈ I) :
    (splitting c a i = 0 → P.signs (left i) + P.signs (right i) = 0) ∧
    (splitting c a i = 1 →
      P.coeff i = (n i : 𝔹) * (P.signs (left i) + P.signs (right i))) := by
  let m := min (P.m (left i)) (P.m (right i))
  rw [P.norm_pair,coeff,← P.minimum_parity i]
  by_cases h : 0 < m
  · rw [P.near_sign hi h]
    constructor
    · intro hz
      rw [hz,mul_zero,mul_zero]
    intro hz
    rcases (P.depth i hi).eq_or_lt with he|he
    · rw [he,hz,Nat.cast_mul]
      ring
    · have hf := P.near_sign hi h
      rw [P.shallow i hi he,CharTwo.add_self_eq_zero,hz,mul_one] at hf
      simp [← hf]
  · have hm : m = 0 := Nat.eq_zero_of_not_pos h
    have he : m < P.e * n i := hm ▸ Nat.mul_pos P.pos_e (hn i hi)
    rw [P.shallow i hi he,CharTwo.add_self_eq_zero]
    change (_ → _) ∧ (_ → (P.f : 𝔹) * ↑m = _)
    simp [hm]

end Point
end TwistCompatibility.Genus2.Local.Star

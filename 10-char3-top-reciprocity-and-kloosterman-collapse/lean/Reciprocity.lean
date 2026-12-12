import Residue
import Elimination

open Polynomial
namespace Top3
local notation "R" => Polynomial (ZMod 3)
variable {B C β b h : R} {M : ℕ}

theorem coprimePC (hbc : IsCoprime B C) : IsCoprime (P B C) C := by
  obtain ⟨s,t,ht⟩ : IsCoprime (B ^ 3) C := hbc.pow_left
  refine ⟨s, t + s * X * C ^ 2, ?_⟩
  unfold P
  linear_combination ht

theorem representatives (hbc : IsCoprime B C) :
    ∃ β b : R, P B C ∣ C * β - B ^ 2 ∧ C ∣ B * b - 1 := by
  obtain ⟨s,t,ht⟩ := coprimePC hbc
  obtain ⟨x,y,hy⟩ := hbc
  refine ⟨t * B ^ 2, x, ⟨-s * B ^ 2, ?_⟩, ⟨-y, ?_⟩⟩
  · linear_combination B ^ 2 * ht
  · linear_combination hy

theorem reciprocity (hbc : IsCoprime B C) (hp : P B C ≠ 0) (hc : C ≠ 0)
    (hβ : P B C ∣ C * β - B ^ 2) (hi : C ∣ B * b - 1)
    (hs : (h * B ^ 2).degree < ↑((P B C * C).natDegree - 1)) :
    psi (P B C) (h * β) = psi C (-h * b) := by
  refine partialFraction hp hc ((coprimePC hbc).mul_dvd ?_ ?_) hs
  · obtain ⟨k,hk⟩ := hβ
    refine ⟨h * (k + b), ?_⟩
    linear_combination h * hk
  · obtain ⟨k,hk⟩ := hi
    refine ⟨h * (β + B ^ 2 * k - X * C ^ 2 * b), ?_⟩
    unfold P
    linear_combination h * B ^ 2 * hk

theorem topReciprocity (hm : 1 ≤ M) (hb : B.natDegree ≤ M - 1)
    (hc : C.natDegree = M - 1) (hc0 : C ≠ 0) (hbc : IsCoprime B C)
    (hβ : P B C ∣ C * β - B ^ 2) (hi : C ∣ B * b - 1)
    (hh : h.degree < ↑(2 * M - 2)) :
    psi (P B C) (h * β) = psi C (-h * b) := by
  have hd := topDegree hm hb hc hc0
  have hp : P B C ≠ 0 := by
    intro he
    rw [he, natDegree_zero] at hd
    omega
  apply reciprocity hbc hp hc0 hβ hi
  by_cases hz : h = 0
  · simp [hz]
  rw [degree_eq_natDegree hz] at hh
  have hh' : h.natDegree < 2 * M - 2 := WithBot.coe_lt_coe.mp hh
  rw [natDegree_mul hp hc0]
  apply lt_of_le_of_lt degree_le_natDegree
  exact WithBot.coe_lt_coe.mpr (show (h * B ^ 2).natDegree < (P B C).natDegree + C.natDegree - 1 from by
    have hle : (h * B ^ 2).natDegree ≤ h.natDegree + (B ^ 2).natDegree := natDegree_mul_le
    rw [natDegree_pow] at hle
    omega)

end Top3

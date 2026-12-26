import GraphMatroidZenithCore.LatinSigns
import GraphMatroidZenithCore.LatinGlobal

/-! Divisibility in the convention using the product of row and column signs. -/

namespace GraphMatroidZenith

variable {p k m n : ℕ}

theorem latinD_eq_rowColumn (hn : Even n) (a : Fin n) : latinD n a = latinRowColumn a := by
  rw [latinRowColumn_eq a (by rwa [Fintype.card_fin]),Fintype.card_fin,latinD]

theorem latinPower_signs (hp : p.Prime) (hp' : 5 ≤ p) (hk : k < p) (hk' : 2 ≤ k)
    (hm : m < p) (hm' : 0 < m) (hn : Even (k*p+m)) (a : Fin (k*p+m)) :
    (p : ℤ)^(k+k/2) ∣ latinRowColumn a := by
  rw [← latinD_eq_rowColumn hn a]
  exact latinReducedPower hp hp' hk hk' hm hm' hn a

theorem latinLong_signs (hp : p.Prime) (hp' : 5 ≤ p) (hk : k < p) (hk' : 2 ≤ k)
    (hm : m < p) (hm' : 0 < m) (hn : Even (k*p+m)) (a : Fin (k*p+m)) :
    (p : ℤ)^(k+1) ∣ latinRowColumn a := by
  rw [← latinD_eq_rowColumn hn a]
  exact latinReduced_global hp hp' hk hk' hm hm' hn a

theorem latinTwoMore_signs (hp : p.Prime) (hp' : 5 ≤ p) (a : Fin (2*p+2)) :
    (p : ℤ)^3 ∣ latinRowColumn a := by
  rw [← latinD_eq_rowColumn ((even_two_mul p).add even_two) a]
  exact latinReduced_twoMore hp hp' a

end GraphMatroidZenith

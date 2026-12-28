import LabuteMildnessAndTameGaloisSystems.LmtParityBits

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

def quadraticLink (a b : ℕ) [Fact b.Prime] : ZMod 2 :=
  if legendreSym b a = -1 then 1 else 0

theorem quadratic_symmetry (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp : p % 4 = 1) (hq : q % 4 = 1) :
    quadraticLink p q = quadraticLink q p := by
  unfold quadraticLink
  rw [legendreSym.quadratic_reciprocity_one_mod_four hp (by omega : q ≠ 2)]

theorem diagonal_symmetric_regime (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp : p % 4 = 1) (hq : q % 4 = 1) :
    diagonalBit p = 0 ∧ diagonalBit q = 0 ∧ quadraticLink p q = quadraticLink q p :=
  ⟨(square_free_case hp).1,(square_free_case hq).1,quadratic_symmetry p q hp hq⟩

end LabuteMildnessAndTameGaloisSystems

end

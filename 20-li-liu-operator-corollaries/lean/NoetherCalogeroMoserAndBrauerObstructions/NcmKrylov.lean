import NoetherCalogeroMoserAndBrauerObstructions.NcmLax

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

open Matrix
variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}

def orbitColumn (A : Matrix (Fin n) (Fin n) R) (t : ℕ) : Fin n → R :=
  (A ^ t) *ᵥ (fun _ => 1)

def krylov (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => orbitColumn A j.val i

theorem orbit_succ (A : Matrix (Fin n) (Fin n) R) (t : ℕ) :
    orbitColumn A (t+1) = A *ᵥ orbitColumn A t := by
  rw [orbitColumn, orbitColumn, mulVec_mulVec, pow_succ']

theorem orbit_zero (A : Matrix (Fin n) (Fin n) R) : orbitColumn A 0 = fun _ => 1 := by
  simp [orbitColumn]

theorem krylov_map (A : Matrix (Fin n) (Fin n) R) (f : R →+* S) :
    (krylov A).map f = krylov (A.map f) := by
  ext i j
  simp only [krylov, orbitColumn, Matrix.map_apply, of_apply, ← Matrix.map_pow, mulVec,
    dotProduct, mul_one, map_sum]

end NoetherCalogeroMoserAndBrauerObstructions

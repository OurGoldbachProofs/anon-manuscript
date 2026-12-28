import ZariskiCancellationCharZeroDimThree.ZczCFamily
import ZariskiCancellationCharZeroDimThree.ZczParametrize

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Stable

variable {R : Type} [CommRing R]

variable {k S : Type} [CommRing k] [CommRing S] [Algebra k R] [Algebra k S]
variable {n : ℕ}

def mapRow (g : R →ₐ[k] S) (v : Row R) : Row S :=
  (g v.1, g v.2.1, g v.2.2.1, g v.2.2.2)

theorem map_pack (g : R →ₐ[k] S) (p : R) (t : Fin n → R) (v : Row R) :
    pack (g p) (fun i => g (t i)) (mapRow g v) = fun i => g (pack p t v i) := by
  funext i
  rcases i with _|(_|(_|(_|(_|i)))) <;> rfl

theorem map_build (g : R →ₐ[k] S) (p c : R) (a : Row R) :
    build (g p) (g c) (mapRow g a) = (mapRow g (build p c a).1, g (build p c a).2) := by
  simp [map_ofNat, build, pullW, axis, qzero, qdiv, ff, jj, q, mapRow]

theorem map_move (g : R →ₐ[k] S) (p c w : R) (a : Row R) :
    move (g p) (g c) (g w) (mapRow g a) = mapRow g (move p c w a) := by
  simp [map_ofNat, move, mapRow, X, dd]

theorem map_forward (g : R →ₐ[k] S) (p c : R) (a : Row R) :
    forward (g p) (g c) (mapRow g a) =
    (mapRow g (forward p c a).1, g (forward p c a).2) := by
  simp only [forward, map_build, map_move]

theorem map_coeff (g : R →ₐ[k] S) (a : Vars n → R) :
    coefficient (fun i => g (a i)) = g (coefficient a) := by
  simp [coefficient, map_prod, tail]

theorem map_equation (g : R →ₐ[k] S) (a : Vars n → R) :
    equation (fun i => g (a i)) = g (equation a) := by
  rw [equation, equation, map_coeff]
  simp [map_ofNat, H, pval, row, rel, X]

theorem map_chart (g : R →ₐ[k] S) (a : Vars n → R) :
    chart (fun i => g (a i)) = ((fun i => g ((chart a).1 i)), g (chart a).2) := by
  have hr : row (fun i => g (a i)) = mapRow g (row a) := rfl
  have hp : pval (fun i => g (a i)) = g (pval a) := rfl
  have ht : tail (fun i => g (a i)) = (fun i => g (tail a i)) := rfl
  simp only [chart, hr, hp, ht, map_coeff, map_forward, map_pack]

end ZariskiCancellationCharZeroDimThree.Stable

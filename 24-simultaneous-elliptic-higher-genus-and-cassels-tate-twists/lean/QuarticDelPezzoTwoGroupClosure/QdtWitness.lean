module
public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdt

/-- For a diagonal pencil with distinct finite slopes no nonzero point
on the first quadric has dependent weighted coordinate rows. -/
theorem pencil_independent {K I : Type} [Field K] [Fintype I] [DecidableEq I]
    (a t x : I → K) (units : ∀ i, a i ≠ 0) (simple : Function.Injective t)
    (quad : ∑ i, a i * x i ^ 2 = 0) (i : I) (nz : x i ≠ 0)
    (u v : K) (h : ∀ j, (u + v*t j) * a j * x j = 0) :
    u = 0 ∧ v = 0 := by
  have kill (j : I) (hj : x j ≠ 0) : u + v*t j = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp (h j)).resolve_right hj)).resolve_right (units j)
  have hv : v = 0 := by
    by_contra vb
    have single (j : I) (_ : j ∈ Finset.univ) (ji : j ≠ i) : a j * x j ^ 2 = 0 := by
      have : x j = 0 := by
        by_contra hj
        exact ji (simple (mul_left_cancel₀ vb
          (add_left_cancel ((kill j hj).trans (kill i nz).symm))))
      simp [this]
    rw [Finset.sum_eq_single i single (by simp)] at quad
    exact mul_ne_zero (units i) (pow_ne_zero _ nz) quad
  exact ⟨by simpa [hv] using kill i nz,hv⟩

def evalInt (f : List ℤ) (x : ℤ) := f.foldr (fun a y => a + x * y) 0

def models : List (List ℤ × ℤ × ℤ) :=
  [([144,-196,20,45,-14,1],12,1770389913600),
   ([144,-204,28,47,-16,1],12,2766234240000),
   ([576,1544,1128,310,32,1],24,2199468323635200),
   ([36,162,238,127,24,1],6,11705508864),
   ([4,-2,0,0,-2,1],2,-401408)]

def diffInt (f : List ℤ) : List ℤ :=
  (f.zipIdx.map (fun z => z.1 * (z.2 : ℤ))).tail

def shifted (n : ℕ) (f : List ℤ) :=
  List.replicate n (0 : ℤ) ++ f ++ List.replicate (9 - n - f.length) 0

def sylvester (f : List ℤ) :=
  ((List.range 4).map fun i => shifted i f) ++
  ((List.range 5).map fun i => shifted i (diffInt f))

theorem odd_points : models.all (fun z =>
    evalInt z.1 0 == z.2.1 ^ 2 && z.2.1 != 0 && z.2.2 != 0 &&
    (sylvester z.1).length == 9) = true := by decide

theorem incompatible_signs {s : ℕ → ℤ}
    (a : s 2 = -1) (b : s 3 = 1) (c : s 7 = -1) (d : s 23 = 1)
    (e : s 31 = -1) (f : s 311 = 1) :
    s 2 * s 3 * s 7 * s 23 * s 31 * s 311 ≠ 1 := by
  rw [a,b,c,d,e,f]
  decide

theorem constraint_counts :
    [(24,18),(24,19),(21,17),(16,13),(7,4)].map (fun p : ℕ × ℕ => p.1 - p.2) =
      [6,5,4,3,3] := by decide

end Qdt

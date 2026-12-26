import AlgebraicLifting.HStar.Stanley

/-! A closed simplex numerator and the coordinates of the Reeve tetrahedra. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar

open Ehrhart MixedVolume Finset Polynomial

theorem simplex_numerator {ι β : Type} [Fintype ι] [Fintype β] (F : Frame β ι) :
    hStar F.simplex = F.numerator (fun _ => 1) :=
  identify (full_dim F.simplex_convex F.simplex_full) F.simplex_series.1 F.simplex_series.2

theorem window_one {x : ℝ} : window 1 x ↔ 0 ≤ x ∧ x < 1 :=
  ⟨fun h => ⟨h.1.1,h.lt one_pos⟩,fun h => ⟨⟨h.1,fun _ => one_pos⟩,
    sub_nonneg.mpr h.2.le,fun he => (ne_of_gt (sub_pos.mpr h.2) he).elim⟩⟩

theorem window_integer {x y : ℝ} (hx : window 1 x) (hy : window 1 y)
    (n : ℤ) (he : x - y = n) : n = 0 := by
  rw [window_one] at hx hy
  have h : (-1 : ℝ) < n ∧ (n : ℝ) < 1 := by constructor <;> linarith
  have hint : (-1 : ℤ) < n ∧ n < 1 := by exact_mod_cast h
  omega

def reeveVertices (r : ℕ) : Fin 4 → Fin 3 → ℤ :=
  ![![0,0,0],![1,0,0],![0,1,0],![1,1,r]]

def reeve (r : ℕ) : Set (Fin 3 → ℝ) :=
  convexHull ℝ (Set.range (embedZ ∘ reeveVertices r))

namespace Reeve

variable {r : ℕ}

def coordinates (r : ℕ) (y : Space (Fin 3)) : Fin 4 → ℝ :=
  let a := y.2 2 / r
  ![y.1 - y.2 0 - y.2 1 + a,y.2 0 - a,y.2 1 - a,a]

theorem lift_formula (r : ℕ) (p : Fin 4 → ℝ) :
    liftMap (embedZ ∘ reeveVertices r) p =
      (p 0 + p 1 + p 2 + p 3,![p 1+p 3,p 2+p 3,p 3*r]) := by
  apply Prod.ext
  · simp [liftMap, Fin.sum_univ_four]
  funext i
  fin_cases i <;> simp [liftMap, Fin.sum_univ_four, reeveVertices, embedGrid]

def liftEquiv (hr : 0 < r) : (Fin 4 → ℝ) ≃ₗ[ℝ] Space (Fin 3) where
  toLinearMap := liftMap (embedZ ∘ reeveVertices r)
  invFun := coordinates r
  left_inv p := by
    have hn : (r : ℝ) ≠ 0 := by positivity
    change coordinates r (liftMap (embedZ ∘ reeveVertices r) p) = p
    rw [lift_formula]
    funext i
    fin_cases i <;> simp [coordinates,hn]
    ring
  right_inv y := by
    have hn : (r : ℝ) ≠ 0 := by positivity
    change liftMap (embedZ ∘ reeveVertices r) (coordinates r y) = y
    rw [lift_formula]
    apply Prod.ext
    · simp [coordinates]
      ring
    funext i
    fin_cases i <;> simp [coordinates,hn]

def frame (hr : 0 < r) : Frame (Fin 4) (Fin 3) :=
  ⟨reeveVertices r,(liftEquiv hr).symm,fun _ => rfl⟩

abbrev Points (hr : 0 < r) := (frame hr).Box (fun _ => 1)

theorem last_injective (hr : 0 < r) (p q : Points hr) (he : p.val.2 2 = q.val.2 2) :
    p = q := by
  have hw (i : Fin 4) := window_integer (p.property i) (q.property i)
  have h₀ := hw 1 (p.val.2 0 - q.val.2 0) (by
    change coordinates r (castGrid p.val) 1 - coordinates r (castGrid q.val) 1 = _
    simp [coordinates,castGrid,embedGrid,he])
  have h₁ := hw 2 (p.val.2 1 - q.val.2 1) (by
    change coordinates r (castGrid p.val) 2 - coordinates r (castGrid q.val) 2 = _
    simp [coordinates,castGrid,embedGrid,he])
  have hxy : p.val.2 = q.val.2 := by
    funext i
    fin_cases i
    · exact sub_eq_zero.mp h₀
    · exact sub_eq_zero.mp h₁
    exact he
  have ht := hw 0 (p.val.1 - q.val.1) (by
    change coordinates r (castGrid p.val) 0 - coordinates r (castGrid q.val) 0 = _
    simp [coordinates,castGrid,hxy])
  exact Subtype.ext (Prod.ext (sub_eq_zero.mp ht) hxy)

end Reeve

end AlgebraicLifting.HStar

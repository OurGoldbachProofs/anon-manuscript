import AllGenusCasselsTate.Alternating

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace AllGenusCasselsTate

namespace Weil
abbrev Plane := F × F

def cross (x y : Plane) := x.1*y.2 + x.2*y.1

theorem along (x y : Plane) (hx : x ≠ 0) :
    cross x y = 0 ↔ y = 0 ∨ y = x := by
  revert x y
  decide

lemma polar {V : Type} [AddCommGroup V] [Module F V] (f g : V →ₗ[F] Plane)
    (zero : ∀ x, cross (f x) (g x) = 0) (x y : V) :
    cross (f x) (g y) = cross (f y) (g x) := by
  have e := zero (x+y)
  rw [map_add,map_add] at e
  apply CharTwo.add_eq_zero.mp
  unfold cross at *
  simp only [Prod.fst_add,Prod.snd_add] at e
  linear_combination e - zero x - zero y

theorem collinear {V : Type} [AddCommGroup V] [Module F V] (f g : V →ₗ[F] Plane)
    (hf : f ≠ 0) (hg : g ≠ 0) (hne : f ≠ g) :
    (∀ x, cross (f x) (g x) = 0) ↔
    ∃ a : Plane, a ≠ 0 ∧ ∀ x, (f x = 0 ∨ f x = a) ∧ (g x = 0 ∨ g x = a) := by
  constructor
  · intro h
    have one : ∃ x, f x ≠ 0 ∧ g x = 0 := by
      by_contra! hn
      have eq (x : V) (hx : f x ≠ 0) : g x = f x :=
        ((along _ _ hx).mp (h x)).resolve_left (hn x hx)
      obtain ⟨y,hy⟩ : ∃ y, f y ≠ 0 := by
        by_contra! z
        exact hf (LinearMap.ext z)
      apply hne
      ext x
      all_goals
        have whole : f x = g x := by
          by_cases e : f x = 0
          · have he := eq (x+y) (by simpa [e] using hy)
            rw [map_add,map_add,eq _ hy] at he
            exact (add_right_cancel he).symm
          exact (eq _ e).symm
        rw [whole]
    obtain ⟨x,hx,gx⟩ := one
    have right (z : V) : g z = 0 ∨ g z = f x := by
      rw [← along _ _ hx,polar f g h x z,gx]
      simp [cross]
    obtain ⟨y,hy⟩ : ∃ y, g y ≠ 0 := by
      by_contra! e
      exact hg (LinearMap.ext e)
    have gy := (right y).resolve_left hy
    refine ⟨f x,hx,fun z => ⟨?_,right z⟩⟩
    rw [← along _ _ hx]
    have comm : ∀ u v, cross u v = cross v u := by
      intro u v
      unfold cross
      ring
    rw [comm,← gy,polar f g h z y]
    rcases right z with e|e
    · simp [e,cross]
    rw [e,← gy,h]
  · rintro ⟨a,_,h⟩ x
    rcases h x with ⟨h₁|h₁,h₂|h₂⟩ <;> simp [h₁,h₂,cross,mul_comm,CharTwo.add_self_eq_zero]

def symplectic (x y : Plane × Plane) := cross x.1 y.1 + cross x.2 y.2

def first (x : Plane) : Plane × Plane := ((x.1,0),(0,0))
def second (x : Plane) : Plane × Plane := ((0,0),(x.1,0))

theorem isotropic : (∀ x y, symplectic (first x) (second y) = 0) ∧
    first (1,0) ≠ 0 ∧ second (1,0) ≠ 0 ∧ first (1,0) ≠ second (1,0) := by
  decide

variable {n : ℕ}

def dot (x y : Fin n → F) := ∑ i, x i * y i

theorem alternating_even (x : Fin n → F) (h : ∑ i, x i = 0) : dot x x = 0 := by
  have idem : ∀ a : F, a*a = a := by decide
  simpa only [dot,idem] using h

/-- Two depth-one collision operators contribute the elementary alternating tensor. -/
theorem star (a b u v : Fin n → F) (adj : dot a b = 1) :
    dot (dot a u • a + dot b u • b) (dot a v • a + dot b v • b) -
      dot (dot a u • a) (dot a v • a) - dot (dot b u • b) (dot b v • b) =
        dot a u * dot b v + dot b u * dot a v := by
  have comm : dot b a = 1 := by simpa only [dot,mul_comm] using adj
  have l (x y z : Fin n → F) : dot (x+y) z = dot x z + dot y z := by
    simp [dot,add_mul,Finset.sum_add_distrib]
  have r (x y z : Fin n → F) : dot z (x+y) = dot z x + dot z y := by
    simp [dot,mul_add,Finset.sum_add_distrib]
  have c (x y : Fin n → F) (s t : F) : dot (s • x) (t • y) = s * t * dot x y := by
    simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [l,r,r,c,c,c,c,adj,comm]
  ring

end Weil

end AllGenusCasselsTate

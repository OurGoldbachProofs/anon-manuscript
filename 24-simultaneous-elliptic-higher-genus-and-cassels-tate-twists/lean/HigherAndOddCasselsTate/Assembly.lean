import HigherAndOddCasselsTate.Grid
import HigherAndOddCasselsTate.Stack
import HigherAndOddCasselsTate.Relations
import HigherAndOddCasselsTate.Transfer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherAndOddCasselsTate
open Module LinearMap

namespace Joint
open Matrix Polynomial
noncomputable section
variable {I J K : Type} [Field K] [Fintype I] [DecidableEq I]

/-- The pivot and kernel sizes may vary with the specialization. -/
structure Chart (K : Type) [Field K] where
  pivot : ℕ
  nullity : ℕ
  P : Pfaffian.Mat pivot K
  A : Pfaffian.Mat pivot K
  B : Matrix (Fin pivot) (Fin nullity) K
  E : Matrix (Fin nullity) (Fin pivot) K
  D : Pfaffian.Mat nullity K
  regular : P.det ≠ 0
  skew : Dᵀ = -D

def polynomial (T : Chart K) := (Stack.pencil T.P T.A T.B T.E T.D).det

theorem odd_campaign (A : Matrix I I K[X]) (B : J → Matrix I I K[X]) (s : Finset J)
    (hb : ∀ i, Laurent.thin (B i)) (odd : (2:K) ≠ 0) (z : J → K) (t : ℕ)
    (generic : Laurent.read (Laurent.joint A B s z).det (2*t) ≠ 0)
    (T : (J → K) → Chart K) (floor : ∀ w, 2*t ≤ (T w).nullity)
    (eq : ∀ w, (Laurent.joint A B s w).det = polynomial (T w)) :
    ∃ w, (∀ i, w i = 0 ∨ w i = 1 ∨ w i = -1) ∧ (T w).nullity = 2*t ∧
      Pfaffian.pf (T w).nullity (T w).D ≠ 0 ∧ Function.Injective (T w).D.mulVec := by
  obtain ⟨w,d,g⟩ := Laurent.descend A B s hb odd z _ generic
  rw [eq,polynomial] at g
  have h := (Stack.detect _ _ _ _ _ _ (by simpa using floor w :
    2*t ≤ Fintype.card (Fin (T w).nullity)) (T w).regular).mp g
  refine ⟨w,fun i => (d i).1,by simpa using h.1,?_,h.2⟩
  have e := (Stack.nonsingular _).mpr h.2
  rw [← Pfaffian.pf_sq odd _ _ (T w).skew] at e
  exact fun bad => e (by rw [bad]; simp)

end
end Joint

namespace Border
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

/-- In the neighbour construction the final extra plane meets only one
old column. The opposite old block is zero. -/
theorem terminal (R L : LinearMap.BilinForm K V) (u v : V →ₗ[K] K)
    (left : Function.Injective L) (right : ∀ y, (∀ x, L x y = 0) → y = 0)
    (x y : V) (a b : K)
    (null : ∀ z w : V, ∀ c d : K,
      R x z + L x w - L z y + a*d - b*c + b*(u z+v w) - d*(u x+v y) = 0) :
    x = 0 ∧ y = 0 ∧ a = 0 ∧ b = 0 := by
  have hb : b = 0 := by simpa using null 0 0 1 0
  subst b
  have hx : x = 0 := by
    apply left
    rw [map_zero]
    exact LinearMap.ext fun w => by simpa using null 0 w 0 0
  subst x
  have hy := right y (fun z => by simpa using null z 0 0 0)
  subst y
  exact ⟨rfl,rfl,by simpa using null 0 0 0 1,rfl⟩

end Border

namespace Cubic
open Primary
variable {G D S V U W : Type} [AddCommGroup G] [Finite G] [AddCommGroup D]
  [AddCommGroup S] [Module (ZMod 3) S] [FiniteDimensional (ZMod 3) S]
  [AddCommGroup V] [Module (ZMod 3) V] [FiniteDimensional (ZMod 3) V]
  [AddCommGroup U] [Module (ZMod 3) U] [FiniteDimensional (ZMod 3) U]
  [AddCommGroup W] [Module (ZMod 3) W]

theorem rank_one_from_isogeny (B : Perfect G D)
    (primary : ∀ x : G, ∃ n : ℕ, (3^n:ℕ) • x = 0)
    (A : Layers (ZMod 3) V W) (t : ℕ)
    (first : Nat.card (layer 3 0 G) = 3^A.dimOne)
    (tail : Nat.card (layer 3 1 G) = 3^A.dimTwo)
    (i : S →ₗ[ZMod 3] V) (j : V →ₗ[ZMod 3] U) (middle : range i = ker j)
    (trivial : finrank (ZMod 3) U = 0) (loss : finrank (ZMod 3) (ker i) = 1)
    (source : finrank (ZMod 3) S = A.tors + 2 + 2*t)
    (reg : rk (A.first.compl₁₂ i i) = 2*t) :
    A.rank = 1 ∧ Nonempty (G ≃+ (Fin (2*t) → ZMod 3)) := by
  have h := (range j).finrank_le
  have a := i.finrank_range_add_finrank_ker
  have c := j.finrank_range_add_finrank_ker
  rw [middle] at a
  have sur : Function.Surjective i := by
    rw [← range_eq_top]
    exact Submodule.eq_top_of_finrank_eq (by rw [middle]; omega)
  rw [Isogeny.full_from_one_side i A.first sur] at reg
  exact rank_one B primary A t first tail (by omega) reg

end Cubic

end HigherAndOddCasselsTate

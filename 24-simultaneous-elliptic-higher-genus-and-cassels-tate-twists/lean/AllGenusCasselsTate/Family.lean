import AllGenusCasselsTate.Joint
import AllGenusCasselsTate.Campaign
import AllGenusCasselsTate.Spanning

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace AllGenusCasselsTate

namespace Family
open Matrix Finset Campaign Spanning
variable {u m g M : ℕ}

/-- Off-diagonal ones in even dimension give a convenient target. -/
def target (u : ℕ) : Square (2*u) :=
  of fun i j => if i = j then 0 else 1

theorem target_sym (u : ℕ) : (target u).IsSymm := by
  ext i j
  simp [target,eq_comm]

theorem target_diag (u : ℕ) (i : Fin (2*u)) : target u i i = 0 := by simp [target]

theorem target_injective (u : ℕ) : Function.Injective (target u).mulVec := by
  change Function.Injective (target u).mulVecLin
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  let a := ∑ i, x i
  have c (i : Fin (2*u)) : x i = a := by
    have e : ∑ j, target u i j * x j = 0 := congrFun hx i
    have d (j : Fin (2*u)) :
        target u i j * x j = x j - if i = j then x j else 0 := by
      by_cases h : i = j <;> simp [target,h]
    simp_rw [d] at e
    rw [sum_sub_distrib,sum_ite_eq,ite_eq_left (mem_univ _)] at e
    exact (sub_eq_zero.mp e).symm
  have z : a = 0 := by
    calc
      a = ∑ _i : Fin (2*u), a := sum_congr rfl fun i _ => c i
      _ = 0 := by
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,
          Nat.cast_ofNat,show (2:F) = 0 by decide,zero_mul,zero_mul]
  exact funext fun i => (c i).trans z

/-- The arithmetic coordinates may vary with the prime. The target matrix
acts by multiplying the first vector before evaluation against the second. -/
structure Coordinates (A : Descent m) (D : Square (2*u)) where
  chart : Vec A.dim →ₗ[F] Vec (2*u)
  onto : Function.Surjective chart
  fiber : LinearMap.ker chart = A.torsion
  evaluation : Pairing (2*u)
  formula : ∀ x y, evaluation x y = dotProduct (D *ᵥ x) y
  comparison : ∀ x y, A.ct x y = evaluation (chart x) (chart y)

def seed {A : Descent m} (c : Coordinates A (target u)) : Seed A u where
  chart := c.chart
  onto := c.onto
  fiber := c.fiber
  block := c.evaluation
  comparison := c.comparison
  reg := by
    intro x y e
    apply target_injective
    funext i
    have h := DFunLike.congr_fun e (Pi.single i (1:F))
    simpa [c.formula] using h

variable {V : Type} [AddCommGroup V] [Module F V]

theorem star_seed (A : ℕ → Descent m) (W : LinearMap.BilinForm F V) (alt : Alt W)
    (v : Fin (2*u) → V) (adj : ∀ i j, i ≠ j → W (v i) (v j) = 1)
    (S : Submodule F (Square (2*u)))
    (reach : ∀ i j, i ≠ j → gram W (axis v i + axis v j) ∈ S)
    (reference : Square (2*u)) (sym : reference.IsSymm) (diag : ∀ i, reference i i = 0)
    (realize : ∀ D ∈ S, ∃ b : Box M, ∀ q, q.Prime → ¬ q ∣ b.N → b.test q →
        Nonempty (Coordinates (A q) (reference + D))) :
    ∃ b : Box M, ∀ q, q.Prime → ¬ q ∣ b.N → b.test q → Exact (A q) u := by
  obtain ⟨D,hD,eq⟩ := affine_target W alt v adj S reach reference (target u) sym
    (target_sym u) diag (target_diag u)
  obtain ⟨b,hb⟩ := realize D hD
  rw [eq] at hb
  refine ⟨b,fun q p hq h => ?_⟩
  obtain ⟨c⟩ := hb q p hq h
  exact initial (seed c)

open Joint Central

/-- Simultaneous realization on a fixed old tag. Only the values at the
specified inertia products are needed, not a full list of central lifts. -/
theorem star_campaign {G : Type} [Group G] {n t : ℕ}
    (hg : 0 < g) (A : ℕ → Descent (2*g)) (R : Route A M)
    (hu : u = if t = 0 then 0 else (t-1)%g + 1)
    (W : LinearMap.BilinForm F V) (alt : Alt W)
    (v : Fin (2*u) → V) (adj : ∀ i j, i ≠ j → W (v i) (v j) = 1)
    (B : Input n →ₗ[F] Input n →ₗ[F] Square (2*u))
    (π : G → Input n) (γ : G → Square (2*u)) (packet : Packet B π γ)
    (star : ∀ i j, i ≠ j → ∃ x, B x x = gram W (axis v i + axis v j))
    (a : G) (reference : Square (2*u)) (sym : reference.IsSymm) (diag : ∀ i, reference i i = 0)
    (window : ∀ b, π b = π a → ∃ w : Box M, ∀ q, q.Prime → ¬ q ∣ w.N → w.test q →
      R.live 1 q ∧ Nonempty (Coordinates (A q) (reference + (γ b - γ a)))) :
    ∃ start : Box M, ∃ L : Finset (List ℕ), M^((t-1)/g+1) ≤ L.card ∧
      ∀ l ∈ L, l.length = (t-1)/g+1 ∧ Exact (A l.prod) t ∧
        ∃ q z, l = q::z ∧ valid start 1 q ∧ walk R.window 1 q z := by
  have reach (i j : Fin (2*u)) (h : i ≠ j) :
      gram W (axis v i + axis v j) ∈ directions B :=
    Submodule.subset_span (star i j h)
  obtain ⟨D,hD,eq⟩ := affine_target W alt v adj (directions B) reach reference
    (target u) sym (target_sym u) diag (target_diag u)
  obtain ⟨b,hb,eb⟩ := (affine_iff packet a (D + γ a)).mpr (by rw [add_sub_cancel_right]; exact hD)
  obtain ⟨start,hstart⟩ := window b hb
  refine ⟨start,all_genus_all_t_short_window_cassels_tate g t hg rfl A R start ?_⟩
  intro q hq good test
  obtain ⟨live,⟨c⟩⟩ := hstart q hq good test
  rw [eb,add_sub_cancel_right,eq] at c
  rw [← hu]
  exact ⟨live,⟨seed c⟩⟩

end Family

end AllGenusCasselsTate

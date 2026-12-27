import AllGenusCasselsTate.Transition
import AllGenusCasselsTate.Kummer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace AllGenusCasselsTate

namespace NonSplit
open Module LinearMap PT
variable {m s t w u : ℕ}

/-- At width one with trivial localization there is no residual alternating rank. -/
theorem growth (a : ℕ → ℕ) (stop : ℕ) (h : ∀ i < stop, Law (a i) (a (i+1)) 1 0) :
    a stop = a 0 + stop := by
  induction stop with
  | zero => simp
  | succ n ih =>
    have e := (dichotomy (h n (by omega))).1.mpr rfl
    rw [e,ih fun i hi => h i (by omega)]
    omega

theorem finish (A : Descent 0) (a : ℕ → ℕ) (init : a 0 = 0)
    (gain : ∀ i < 2*t, Law (a i) (a (i+1)) 1 0)
    (last : Law (a (2*t)) A.dim 0 0)
    (perfect : Function.Injective A.ct) : Exact A t := by
  have d := growth a (2*t) gain
  have z := PT.zero last
  apply exact_of_full A (by omega)
  rw [rk,finrank_range_of_inj perfect,finrank_pi,Fintype.card_fin]
  omega

/-- At a width equal to the rational torsion dimension the newly ramified
torsion classes already account for the entire relaxed image. -/
theorem rational_width (h : Law s t m 0) (tors : s+m ≤ t) : t = s+m := by
  have b := bounds h
  omega

theorem forced_two (h : Law s t 2 0) (tors : s+1 ≤ t) : t = s+2 := by
  obtain ⟨_,n,e,a,b⟩ := h
  omega

/-- Two possible ramified choices on a symplectic plane. -/
theorem plane_toggle (B W : LinearMap.BilinForm F (Vec 2)) (hb : Alt B)
    (hw : Alt W) (he : W (Pi.single 0 1) (Pi.single 1 1) = 1) :
    B = 0 ∨ B = W := by
  let e : Vec 2 := Pi.single 0 1
  let f : Vec 2 := Pi.single 1 1
  have dec (x : Vec 2) : x = x 0 • e + x 1 • f := by
    funext i
    fin_cases i <;> simp [e,f]
  have formula (A : LinearMap.BilinForm F (Vec 2)) (h : Alt A) (x y : Vec 2) :
      A x y = (x 0 * y 1 + x 1 * y 0) * A e f := by
    conv_lhs => rw [dec x,dec y]
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul,h e,h f,symmetry A h f e]
    ring
  rcases (by decide : ∀ z : F, z = 0 ∨ z = 1) (B e f) with a|a
  · left
    exact LinearMap.ext fun x => LinearMap.ext fun y => by simp [formula B hb x y,a]
  right
  change W e f = 1 at he
  exact LinearMap.ext fun x => LinearMap.ext fun y => by
    rw [formula B hb x y,formula W hw x y,a,he]

variable {E V : Type} [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

/-- A class-two cochain on a possibly nontrivial torsion representation.
The kernel part of its central coordinate is fixed under conjugation. -/
theorem central_shift {G : Type} [Group G] (ρ : G →* (V ≃ₗ[F] V))
    (W : LinearMap.BilinForm F V) (a b : G → V) (c : G → F)
    (cocycle : ∀ x y, a (x*y) = a x + ρ x (a y))
    (cup : ∀ x y, c (x*y) = c x + c y + W (a x) (ρ x (b y)))
    (k : G) (trivial : ρ k = 1) (ak : a k = 0) (bk : b k = 0) (g : G) :
    c (g*k) = c g + c k ∧ c (k*g) = c k + c g ∧ c (g*k*g⁻¹) = c k := by
  have l : c (g*k) = c g + c k := by simp [cup g k,bk]
  have r : c (k*g) = c k + c g := by simp [cup k g,ak]
  have z : c 1 = 0 := by
    have h := cup k 1
    simp [ak] at h
    exact h
  refine ⟨l,r,?_⟩
  have e := cup g g⁻¹
  rw [mul_inv_cancel,z] at e
  rw [cup,l,cocycle,ak,map_zero,add_zero,map_mul,trivial,mul_one]
  linear_combination -e

theorem square_value {G : Type} [Group G] (ρ : G →* (V ≃ₗ[F] V))
    (W : LinearMap.BilinForm F V) (a b : G → V) (c : G → F)
    (cup : ∀ x y, c (x*y) = c x + c y + W (a x) (ρ x (b y)))
    (x : G) (trivial : ρ x = 1) : c (x*x) = W (a x) (b x) := by
  rw [cup,CharTwo.add_self_eq_zero,zero_add,trivial]
  rfl

/-- A square calculated after an odd-order lift retains its central bit. -/
theorem odd_power {G : Type} [Group G] (k g : G) (comm : Commute k g)
    (k2 : k*k = 1) (a : ℕ) (odd : Odd a) (order : g^a = 1) :
    (k*g)^a = k := by
  rw [comm.mul_pow,order,mul_one]
  obtain ⟨l,rfl⟩ := odd
  rw [pow_succ,pow_mul,sq,k2,one_pow,one_mul]

end NonSplit

end AllGenusCasselsTate

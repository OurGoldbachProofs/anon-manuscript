import E6FamilyStability
import E6RootRigidity
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
noncomputable section
namespace E6Orbit
open Finset E6RootRigidity E6FamilyStability

abbrev V := EuclideanSpace ℝ (Fin 6)
def energy (M : Set V) : ℝ := ∑' v : M, (‖(v:V)‖^8)⁻¹
def length (v : V) := 100 * Real.pi * ‖v‖^2
def window (M : Set V) :=
  {v ∈ M | 494 ≤ length v ∧ length v ≤ 562}.ncard = 72 ∧
    ∀ v ∈ M, v ≠ 0 → (494 ≤ length v ∧ length v ≤ 562) ∨ 878 ≤ length v

def orbit (R M : Set V) := ∃ A : V ≃ₗᵢ[ℝ] V, A '' R = M

theorem rotation (R M : Set V) (h : orbit R M) : energy M = energy R := by
  obtain ⟨A,rfl⟩ := h
  unfold energy
  rw [← (Equiv.Set.image A R A.injective).tsum_eq]
  exact tsum_congr fun v => by
    change (‖A (v:V)‖ ^ 8)⁻¹ = _
    rw [A.norm_map]

structure ContactData where
  parts : List Part
  trace : ℝ
  total : lines parts = 36
  classify : (∀ z ∈ parts, z ∈ parts6) ∨ parts = [(36,20)]
  rank : 216 ≤ trace
  triangles : trace ≤ 36 + contacts parts*(841/3000:ℝ) +
    (1260-(contacts parts:ℝ))*(22/100)^2

-- Geometric and moment inputs to the equality case, after identifying the type.
structure Deformation (R M : Set V) where
  A : V ≃ₗ[ℝ] V
  image : A '' R = M
  scale : ℝ
  X : ℝ
  t : ℝ
  alpha : ℝ
  r : ℝ
  mu : ℝ
  eig : Fin 6 → ℝ
  coord : V → Fin 6 → ℝ
  index : ℕ
  indexPos : 1 ≤ index
  detBound : (index:ℝ)^2 ≤ mu^6
  base : 523 ≤ X
  mean : scale = X*mu
  short : scale ≤ 562
  variance : scale^2*r/24 ≤ (562-scale)*(scale-494)
  amgm : 1 ≤ mu
  product : mu^6 * ∏ i, (1+eig i) = (index:ℝ)^2
  norm : ∀ v, ‖A v‖^2 = mu*(‖v‖^2 + ∑ i, eig i * (coord v i)^2)
  radius : r = ∑ i, (eig i)^2
  cube : -(3/10)*r ≤ t ∧ t ≤ (3/10)*r
  weights : 1/2 ≤ alpha ∧ alpha ≤ 3/5
  moment : (1+4*(4+1)*r/48-20*((1-alpha)*t/60+alpha*(r/300-25*r^2/1152)))*energy R ≤
    mu^4*energy M
  distortion : mu^4 ≤ 1+4*r/12-4*t/18+1/3*r^2

theorem shape (R M : Set V) (D : Deformation R M) :
    D.index = 1 ∧ D.r ≤ 21/200 := by
  have hx := D.base
  have hm := D.amgm
  have he := D.mean
  have hs := D.short
  have h1 : 523 ≤ D.scale := by nlinarith
  have h2 : D.mu ≤ 562/523 := by nlinarith
  constructor
  · have h := pow_le_pow_left₀ (show 0 ≤ D.mu by linarith) h2 6
    have hi : (D.index:ℝ) < 2 := by nlinarith [D.detBound]
    have hj : D.index < 2 := by exact_mod_cast hi
    have := D.indexPos
    omega
  have hr : 0 ≤ D.r := by rw [D.radius]; positivity
  have h3 : (523:ℝ)^2 ≤ D.scale^2 := by nlinarith
  linarith only [D.variance,mul_le_mul_of_nonneg_right h3 hr,sq_nonneg (D.scale-528)]

theorem round (R M : Set V) (D : Deformation R M) (hz : D.r = 0) : orbit R M := by
  have hs := D.radius.symm.trans hz
  have h (i : Fin 6) : D.eig i = 0 := by
    have he := single_le_sum (s:=univ) (f:=fun j => D.eig j ^ 2)
      (fun j _ => sq_nonneg _) (mem_univ i)
    rw [hs] at he
    nlinarith
  have hq := D.product
  rw [(shape R M D).1] at hq
  simp [h] at hq
  have he : D.mu = 1 := (pow_left_inj₀ (zero_le_one.trans D.amgm) zero_le_one
      (show 6 ≠ 0 by decide)).mp (by simpa using hq)
  have hn (v : V) : ‖D.A v‖ = ‖v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa only [h,zero_mul,sum_const_zero,add_zero,he,one_mul] using D.norm v
  exact ⟨⟨D.A,hn⟩,D.image⟩

theorem strict (R M : Set V) (D : Deformation R M) (hr : 0 < D.r)
    (hp : 0 < energy R) : energy R < energy M := by
  have hv := integerEnergy D.r D.t D.alpha 4 20 (1/3)
    (1+4*(4+1)*D.r/48-20*((1-D.alpha)*D.t/60+D.alpha*(D.r/300-25*D.r^2/1152)))
    (D.mu^4) hr (shape _ _ D).2 D.cube D.weights.1 (D.weights.2.trans (by norm_num))
    (Or.inl ⟨rfl,rfl,rfl,D.weights.2⟩) le_rfl D.distortion
  apply lt_of_mul_lt_mul_left _ (pow_nonneg (zero_le_one.trans D.amgm) 4)
  linarith only [mul_lt_mul_of_pos_right hv hp,mul_pos hr hp,D.moment]

theorem equality (R M : Set V) (hp : 0 < energy R)
    (barrier : energy M ≤ energy R → window M)
    (system : window M → ContactData)
    (lift : ∀ w : window M, (system w).parts = [(36,20)] → Nonempty (Deformation R M)) :
    energy R ≤ energy M ∧ (energy M = energy R ↔ orbit R M) := by
  have he (h : energy M ≤ energy R) : orbit R M := by
    let w := barrier h
    let C := system w
    have hh := ade6 C.parts C.trace C.classify C.total C.rank C.triangles
    obtain ⟨D⟩ := lift w hh
    have hr : 0 ≤ D.r := by rw [D.radius]; positivity
    rcases hr.eq_or_lt with e|e
    · exact round R M D e.symm
    exact False.elim (not_lt.mpr h (strict _ _ D e hp))
  refine ⟨?_,fun h => he h.le,rotation R M⟩
  by_contra! h
  exact h.ne (rotation _ _ (he h.le))

theorem minimum (R : Set V) (lattices : Set (Set V)) (hR : R ∈ lattices)
    (hp : 0 < energy R)
    (barrier : ∀ M ∈ lattices, energy M ≤ energy R → window M)
    (system : ∀ M ∈ lattices, window M → ContactData)
    (lift : ∀ M, ∀ h : M ∈ lattices, ∀ w : window M, (system M h w).parts = [(36,20)] →
      Nonempty (Deformation R M)) : sInf (energy '' lattices) = energy R := by
  apply IsLeast.csInf_eq
  refine ⟨⟨R,hR,rfl⟩,?_⟩
  rintro _ ⟨M,hM,rfl⟩
  exact (equality R M hp (barrier M hM) (system M hM) (lift M hM)).1
end E6Orbit

#print axioms E6Orbit.rotation
#print axioms E6Orbit.shape
#print axioms E6Orbit.round
#print axioms E6Orbit.strict
#print axioms E6Orbit.equality
#print axioms E6Orbit.minimum

import E6WindowChain
import RootArithmetic
import WeylRank
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
noncomputable section

namespace E6MomentLift
open E6Orbit Finset RootArithmetic

def truncMass : ℝ := (mass : ℝ) / common
def truncSixth : ℝ := (raw : ℝ) / common

theorem truncation :
    truncMass < 7353/1000 ∧ 2000*truncSixth > 9000*truncMass+4*7353 ∧
    5000*truncSixth+2*7353 < 35000*truncMass := by
  have c : 0 < common := by decide +kernel
  have ch : (0:ℝ) < common := by exact_mod_cast c
  have e : 1000*(mass:ℝ) < 7353*common ∧
      2000*(raw:ℝ) > 9000*mass+4*7353*common ∧
      5000*(raw:ℝ)+2*7353*common < 35000*mass := by exact_mod_cast alphaData
  unfold truncMass truncSixth
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> linarith only [e.1,e.2.1,e.2.2]

theorem momentWeight (a t h : ℝ) (ht : 0 < t) (he : t ≤ 7353/1000)
    (ha : a*t = truncSixth-6*truncMass+h)
    (hl : -3/2*(t-truncMass) ≤ h) (hh : h ≤ t-truncMass) :
    1/2 ≤ a ∧ a ≤ 3/5 :=
  WeylRank.alpha a truncMass t truncSixth h ht he ha truncation.2.1 truncation.2.2 hl hh

theorem variance (L : Fin 72 → ℝ) (s r : ℝ)
    (hl : ∀ i, 494 ≤ L i) (hu : ∀ i, L i ≤ 562)
    (mean : ∑ i, L i = 72*s) (sq : ∑ i, (L i)^2 = 72*s^2 + 3*s^2*r) :
    s ≤ 562 ∧ s^2*r/24 ≤ (562-s)*(s-494) := by
  have h := sum_le_sum (s:=univ) (fun i _ => hu i)
  have k := sum_le_sum (s:=univ) (f:=fun i => L i ^ 2 + 562*494)
    (g:=fun i => (562+494)*L i) (fun i _ => by
      linarith only [mul_nonneg (sub_nonneg.mpr (hu i)) (sub_nonneg.mpr (hl i))])
  rw [sum_add_distrib,← mul_sum _ _ (562+494),sq,mean] at k
  simp only [mean,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h k
  constructor <;> linarith

theorem indexOne (j : ℕ) (s X mu : ℝ) (hj : 1 ≤ j)
    (hd : (j:ℝ)^2 ≤ mu^6) (hm : 0 < mu) (hx : 523 ≤ X)
    (hs : s = X * mu) (ht : s ≤ 562) : j = 1 ∧ 1 ≤ mu := by
  have hu : mu ≤ 562/523 := by nlinarith
  have h := pow_le_pow_left₀ hm.le hu 6
  have e : (j:ℝ) < 2 := by nlinarith
  have e' : j < 2 := by exact_mod_cast e
  have eq : j = 1 := by omega
  refine ⟨eq,?_⟩
  rw [eq,Nat.cast_one,one_pow] at hd
  by_contra! hlt
  have p := pow_lt_pow_left₀ hlt hm.le (show 6 ≠ 0 by decide)
  rw [one_pow] at p
  exact not_lt.mpr hd p

-- The map starts as a sublattice inclusion. The last geometric input specifies
-- what index one means, before that index has been determined.
structure Input (R M : Set V) where
  A : V ≃ₗ[ℝ] V
  j : ℕ
  image : j = 1 → A '' R = M
  X : ℝ
  s : ℝ
  t : ℝ
  mu : ℝ
  r : ℝ
  alpha : ℝ
  eig : Fin 6 → ℝ
  coord : V → Fin 6 → ℝ
  L : Fin 72 → ℝ
  low : ∀ i, 494 ≤ L i
  high : ∀ i, L i ≤ 562
  first : ∑ i, L i = 72*s
  second : ∑ i, (L i)^2 = 72*s^2 + 3*s^2*r
  base : 523 ≤ X
  mean : s = X*mu
  jp : 1 ≤ j
  detBound : (j:ℝ)^2 ≤ mu^6
  pos : 0 < mu
  product : mu^6 * ∏ i, (1+eig i) = (j:ℝ)^2
  norm : ∀ v, ‖A v‖^2 = mu*(‖v‖^2 + ∑ i, eig i * (coord v i)^2)
  radius : r = ∑ i, (eig i)^2
  cube : -(3/10)*r ≤ t ∧ t ≤ (3/10)*r
  massAll : ℝ
  residual : ℝ
  mt : 0 < massAll
  ceiling : massAll ≤ 7353/1000
  combine : alpha*massAll = truncSixth-6*truncMass+residual
  left : -3/2*(massAll-truncMass) ≤ residual
  right : residual ≤ massAll-truncMass
  moment : j = 1 → 1/2 ≤ alpha → alpha ≤ 3/5 →
    (1+4*(4+1)*r/48-20*((1-alpha)*t/60+alpha*(r/300-25*r^2/1152)))*energy R ≤
    mu^4*energy M
  distortion : j = 1 → mu^4 ≤ 1+4*r/12-4*t/18+1/3*r^2

theorem lift {R M : Set V} (p : Input R M) : Nonempty (Deformation R M) := by
  obtain ⟨ht,hv⟩ := variance p.L p.s p.r p.low p.high p.first p.second
  obtain ⟨hj,hm⟩ := indexOne p.j p.s p.X p.mu p.jp p.detBound p.pos p.base p.mean ht
  have a := momentWeight p.alpha p.massAll p.residual p.mt p.ceiling p.combine p.left p.right
  exact ⟨⟨p.A,p.image hj,p.s,p.X,p.t,p.alpha,p.r,p.mu,p.eig,p.coord,p.j,p.jp,p.detBound,
    p.base,p.mean,ht,hv,hm,p.product,p.norm,p.radius,p.cube,a,p.moment hj a.1 a.2,p.distortion hj⟩⟩

theorem orbitFromRows (R M : Set V) (hp : 0 < energy R) (x y cap : ℝ)
    (P : E6WindowChain.Prices M x y cap) (hcap : energy R ≤ cap)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : ∀ v ∈ M, v ≠ 0 → x ≤ length v)
    (hw : ∃ v ∈ M, v ≠ 0 ∧ length v = x) (hs : x < 820)
    (hn : Even (E6WindowChain.cut M 570).ncard)
    (system : window M → ContactData)
    (geom : ∀ w : window M, (system w).parts = [(36,20)] → Nonempty (Input R M)) :
    energy R ≤ energy M ∧ (energy M = energy R ↔ orbit R M) :=
  E6Orbit.equality R M hp (fun h => E6WindowChain.barrier P hx hy hm hw hs hn (h.trans hcap))
    system (fun w eq => (geom w eq).elim lift)
end E6MomentLift

#print axioms E6MomentLift.truncation
#print axioms E6MomentLift.momentWeight
#print axioms E6MomentLift.variance
#print axioms E6MomentLift.indexOne
#print axioms E6MomentLift.lift
#print axioms E6MomentLift.orbitFromRows

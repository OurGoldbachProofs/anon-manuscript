import PoissonMaster.MasterTheorem

namespace PoissonMaster
open Filter Topology
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

def massTerm (p : ℚ) (u v : Term) : ℚ :=
  let i := u.i+v.i+2*(u.j+v.j)
  let t := 2*(u.t+v.t)
  u.n*v.n*moment p (u.j+v.j)*beta p i (t+1)/(t+1:ℕ)

def centerTerm (p k : ℚ) (u v : Term) : ℚ :=
  let i := u.i+v.i+2*(u.j+v.j)
  let t := 2*(u.t+v.t)
  let z := (2*u.t+1)*(2*v.t+1)
  u.n*v.n*moment p (u.j+v.j)*k*beta p i (t+2)/z

def edgeTerm (p c : ℚ) (u v : Term) := u.n*v.n*c*link p u v

theorem splitEntry (p c k b : ℚ) :
    entry p c k b = fun u v =>
      b*centerTerm p k u v + (2*b)*edgeTerm p c u v + (-1)*massTerm p u v := by
  funext u v
  unfold entry centerTerm edgeTerm massTerm
  dsimp only
  ring

theorem sum2Linear (b : ℚ) (f g h : Term → Term → ℚ) (ts : List Term) :
    sum2 (fun u v => b*f u v+(2*b)*g u v+(-1)*h u v) ts =
    b*sum2 f ts+(2*b)*sum2 g ts-sum2 h ts := by
  simp only [sum2,List.sum_map_add,List.sum_map_mul_left]
  ring

structure Ray where
  c : ℚ
  k : ℚ
  b : ℚ
  d : List ℚ
  pen : List ℚ
  terms : List Term

namespace Ray
variable (R : Ray)

def mass := sum2 (massTerm (R.c*R.c)) (expand R.d R.terms)
def center := sum2 (centerTerm (R.c*R.c) R.k) (expand R.d R.terms)
def edge := sum2 (edgeTerm (R.c*R.c) R.c) (expand R.d R.terms)
def debit := sum2 (penalty (R.c*R.c) R.pen) R.terms / 2
def difference := surplus R.c R.k R.b R.d R.pen R.terms

theorem accounting : R.difference = R.b*(R.center-R.debit+2*R.edge) - R.mass := by
  unfold difference surplus center debit edge mass
  rw [splitEntry,sum2Linear]
  ring

def mixed : Ray := ⟨427/1000,2,soBand,[50,-35,72],
  [0,0,50*87,-35*87-50*109,72*87+35*109+50*72,-72*109-35*72,72*72],soTape⟩
def cubic : Ray := ⟨42706/100000,2,cubicBand,[50,-35,72],
  [0,0,50*87,-35*87-50*109,72*87+35*109+50*72,-72*109-35*72,72*72],cubicTape⟩
def evenSO : Ray := ⟨7/10,1,3727/5000,[329^2,-2*329*250,250^2],
  [0,0,0,0,250^4,-2*250^4,250^4],evenTape⟩
def symplectic : Ray := ⟨9307/25000,5/2,186141/500000,[1],[],block 0 0 [1]⟩

theorem positiveMixed : 0 < mixed.difference := mixedTest.2.2.2
theorem positiveCubic : 0 < cubic.difference := cubicTest.2.2.2
theorem positiveEven : 0 < evenSO.difference := evenTest.2.2.2.2
theorem positiveSymplectic : 0 < symplectic.difference := by decide +kernel

end Ray

variable {τ : Type*} {κ : τ → Type*} [∀ j, Fintype (κ j)]
    {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] {W : ∀ j, WickSystem (κ j) Ω}
    {T : ∀ j, Test (κ j)} {F : ∀ j, Formula (W j) (T j)}

/-- The four cutoff limits are separate. K includes the common density
normalization. No assertion about a sign or a positive proportion is an input. -/
structure PoissonApproximation (T : ∀ j, Test (κ j)) (R : Ray) (l : Filter τ) (K : ℝ) : Prop where
  positive : 0 < K
  bandwidth : Tendsto (fun j => (T j).b) l (𝓝 (R.b:ℝ))
  norm : Tendsto (fun j => (T j).G) l (𝓝 (K*R.mass))
  center : Tendsto (fun j => (T j).k*(∑ i, (T j).v i^2)) l (𝓝 (K*R.center))
  deletion : Tendsto (fun j => (T j).E) l (𝓝 (K*R.edge))
  penalty : Tendsto (fun j => |(T j).slope| * (T j).charge) l (𝓝 (K*R.debit))

def PositiveProportion (H : ∀ j, (F j).Truncation) : Prop :=
  ∃ j, ∃ ξ δ : ℝ, 0 < ξ ∧ ξ ≤ 1 ∧ 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ (H j).probability ξ n

theorem poissonRay (H : ∀ j, (F j).Truncation) {R : Ray} {l : Filter τ} [l.NeBot] {K : ℝ}
    (limits : PoissonApproximation T R l K) (h : 0 < R.difference) :
    PositiveProportion H := by
  have conv := (limits.center.sub limits.penalty).add (limits.deletion.const_mul 2)
  apply poissonMaster H l R.b (K*R.center-K*R.debit+2*(K*R.edge)) (K*R.mass)
    limits.bandwidth conv limits.norm
  rw [R.accounting] at h
  have hp : (0:ℝ) < ((R.b*(R.center-R.debit+2*R.edge) - R.mass : ℚ):ℝ) := by exact_mod_cast h
  push_cast at hp
  linarith only [mul_pos limits.positive hp]

theorem certifiedFamilies (H : ∀ j, (F j).Truncation) {l : Filter τ} [l.NeBot] {K : ℝ}
    (limits : PoissonApproximation T Ray.mixed l K ∨ PoissonApproximation T Ray.evenSO l K ∨
      PoissonApproximation T Ray.symplectic l K ∨ PoissonApproximation T Ray.cubic l K) :
    PositiveProportion H := by
  rcases limits with h|h|h|h
  · exact poissonRay H h Ray.positiveMixed
  · exact poissonRay H h Ray.positiveEven
  · exact poissonRay H h Ray.positiveSymplectic
  · exact poissonRay H h Ray.positiveCubic

end
end PoissonMaster

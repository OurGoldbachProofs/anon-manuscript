import PoissonMaster.MarkedJumps
import PoissonMaster.PoissonLimit

namespace PoissonMaster
open Filter Topology
noncomputable section
set_option maxHeartbeats 1600000

theorem sumScale {ι : Type*} (L : List ι) (f : ι → ℝ) (g : ι → ℚ) (K : ℝ)
    (h : ∀ i, f i = K*(g i:ℝ)) :
    (L.map f).sum = K*((L.map g).sum:ℚ) := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons,List.sum_cons,h,ih,Rat.cast_add,mul_add]

namespace MarkedLaw
variable {p : ℚ} (D : MarkedLaw p)

def massIntegral (u v : Term) : ℝ :=
  let t := 2*(u.t+v.t)
  (u.n:ℝ)*v.n*D.monomial (u.j+v.j) (u.i+v.i) (t+1)/(t+1:ℕ)

def centerIntegral (k : ℚ) (u v : Term) : ℝ :=
  let t := 2*(u.t+v.t)
  let z := (2*u.t+1)*(2*v.t+1)
  (u.n:ℝ)*v.n*k*D.monomial (u.j+v.j) (u.i+v.i) (t+2)/z

def penaltyIntegral (ds : List ℚ) (u v : Term) : ℝ :=
  let t := 2*(u.t+v.t)
  let z := (2*u.t+1)*(2*v.t+1)
  (u.n:ℝ)*v.n/z * (ds.zipIdx.map fun (val,l) =>
    (val:ℝ)*D.monomial (u.j+v.j) (u.i+v.i+l) t).sum

def edgeIntegral (c : ℚ) (u v : Term) : ℝ :=
  (u.n:ℝ)*v.n*c*((List.range (u.j+1)).map fun f =>
    ((List.range (v.t+1)).map fun e =>
      let m := 2*(u.j-f+v.t-e)
      let r := 2*(u.t+e)+1
      let z := 1+u.i+v.i+2*(u.j+v.j+v.t-e)
      (Nat.choose u.j f : ℝ)*Nat.choose (2*v.t) (2*e) *
        D.monomial (f+v.j) v.i m *
        (∫ s in (0:ℝ)..1, s^((p:ℝ)+z-1)*(1-s)^r) / r).sum).sum

theorem massEval (u v : Term) :
    D.massIntegral u v = D.scale*(massTerm p u v:ℝ) := by
  unfold massIntegral massTerm
  dsimp only
  rw [D.integrate]
  push_cast
  ring

theorem centerEval (k : ℚ) (u v : Term) :
    D.centerIntegral k u v = D.scale*(centerTerm p k u v:ℝ) := by
  unfold centerIntegral centerTerm
  dsimp only
  rw [D.integrate]
  push_cast
  ring

theorem penaltyEval (ds : List ℚ) (u v : Term) :
    D.penaltyIntegral ds u v = D.scale*(penalty p ds u v:ℝ) := by
  let t := 2*(u.t+v.t)
  let i := u.i+v.i+2*(u.j+v.j)
  have h := sumScale ds.zipIdx
    (fun (a,l) => (a:ℝ)*D.monomial (u.j+v.j) (u.i+v.i+l) t)
    (fun (a,l) => a*beta p (i+l) t) (D.scale * (moment p (u.j+v.j):ℝ)) (by
      rintro ⟨a,l⟩
      dsimp only
      rw [D.integrate,show u.i+v.i+l+2*(u.j+v.j) = i+l by unfold i; omega,Rat.cast_mul]
      ring)
  unfold penaltyIntegral penalty
  dsimp only
  rw [h]
  unfold i t
  simp only [Rat.cast_mul,Rat.cast_div,Rat.cast_natCast]
  ring

theorem edgeEval (c : ℚ) (u v : Term) :
    D.edgeIntegral c u v = D.scale*(edgeTerm p c u v:ℝ) := by
  unfold edgeIntegral edgeTerm link
  rw [Rat.cast_mul, Rat.cast_mul,Rat.cast_mul,mul_left_comm D.scale]
  congr 1
  apply sumScale
  intro f
  apply sumScale
  intro e
  dsimp only
  rw [D.integrate,betaBochner p D.hp]
  push_cast
  ring

end MarkedLaw

def realSum (f : Term → Term → ℝ) (ts : List Term) :=
  (ts.map fun u => (ts.map (f u)).sum).sum

theorem realSumScale (f : Term → Term → ℝ) (g : Term → Term → ℚ) (K : ℝ)
    (h : ∀ u v, f u v = K*(g u v:ℝ)) (ts : List Term) :
    realSum f ts = K*(sum2 g ts:ℝ) := by
  refine sumScale ts _ _ K ?_
  intro u
  exact sumScale ts _ _ K (h u)

variable {τ : Type*} {κ : τ → Type*} [∀ j, Fintype (κ j)]
    {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] {W : ∀ j, WickSystem (κ j) Ω}
    {T : ∀ j, Test (κ j)} {F : ∀ j, Formula (W j) (T j)}

/-- Convergence of the four Wick pairings to real integrals. The integrals
use only a marked density, without any assumed formula for its moments. -/
structure WickIntegrals (T : ∀ j, Test (κ j)) (R : Ray) (l : Filter τ)
    (D : MarkedLaw (R.c*R.c)) : Prop where
  bandwidth : Tendsto (fun j => (T j).b) l (𝓝 (R.b:ℝ))
  norm : Tendsto (fun j => (T j).G) l
    (𝓝 (realSum D.massIntegral (expand R.d R.terms)))
  center : Tendsto (fun j => (T j).k*(∑ i, (T j).v i^2)) l
    (𝓝 (realSum (D.centerIntegral R.k) (expand R.d R.terms)))
  deletion : Tendsto (fun j => (T j).E) l
    (𝓝 (realSum (D.edgeIntegral R.c) (expand R.d R.terms)))
  penalty : Tendsto (fun j => |(T j).slope| * (T j).charge) l
    (𝓝 (realSum (D.penaltyIntegral R.pen) R.terms/2))

theorem WickIntegrals.evaluate {l : Filter τ} {R : Ray} {D : MarkedLaw (R.c*R.c)}
    (limits : WickIntegrals T R l D) : PoissonApproximation T R l D.scale := by
  obtain ⟨b,n,c,e,d⟩ := limits
  rw [realSumScale _ _ _ D.massEval] at n
  rw [realSumScale _ _ _ (D.centerEval R.k)] at c
  rw [realSumScale _ _ _ (D.edgeEval R.c)] at e
  rw [realSumScale _ _ _ (D.penaltyEval R.pen)] at d
  refine ⟨D.scalePositive,b,n,c,e,?_⟩
  rw [Ray.debit,Rat.cast_div,Rat.cast_ofNat,← mul_div_assoc]
  exact d

theorem markedMaster (H : ∀ j, (F j).Truncation) {l : Filter τ} [l.NeBot]
    {R : Ray} {D : MarkedLaw (R.c*R.c)}
    (limits : WickIntegrals T R l D)
    (family : R = Ray.mixed ∨ R = Ray.cubic ∨ R = Ray.evenSO ∨ R = Ray.symplectic) :
    PositiveProportion H := by
  apply poissonRay H limits.evaluate
  rcases family with rfl|rfl|rfl|rfl
  · exact Ray.positiveMixed
  · exact Ray.positiveCubic
  · exact Ray.positiveEven
  · exact Ray.positiveSymplectic

end
end PoissonMaster

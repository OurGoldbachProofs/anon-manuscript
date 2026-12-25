import PoissonMaster.WickMoments
import PoissonMaster.MasterTheorem

/-! Contract a finite array of real shape coefficients against a common column
system. No restriction is put on the signed Gram outside the specified zone. -/
namespace PoissonMaster
namespace Gaussian
open Filter Topology Finset
noncomputable section
set_option maxHeartbeats 800000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def edge (a b : ι → ℕ) (k : ι) := if a=up k b then multiFact a else 0

theorem multiFact_up (k : ι) (a : ι → ℕ) :
    multiFact (up k a) = (up k a k : ℝ) * multiFact a := by
  have rest : (∏ i ∈ univ.erase k, ((up k a i).factorial:ℝ)) =
      ∏ i ∈ univ.erase k, ((a i).factorial:ℝ) :=
    prod_congr rfl fun i hi => by simp [up,(mem_erase.mp hi).1]
  unfold multiFact
  rw [← mul_prod_erase _ _ (mem_univ k),
    ← mul_prod_erase univ (fun i => ((a i).factorial:ℝ)) (mem_univ k), rest]
  simp only [up, ↓reduceIte,Nat.factorial_succ,Nat.cast_mul,mul_assoc]

theorem edge_lower (a b : ι → ℕ) (k : ι) :
    b k * (if a=down k b then multiFact a else 0) = edge b a k := by
  have inv : down k (up k a) = a := by
    funext i
    simp [down,up]
  unfold edge
  by_cases h : b=up k a
  · subst b
    rw [inv,ite_eq_left rfl,ite_eq_left rfl,multiFact_up]
  rw [ite_eq_right h]
  by_cases z : b k = 0
  · simp [z]
  have ne : a ≠ down k b := by
    intro e
    apply h
    rw [e]
    funext i
    by_cases hi : i=k
    · simp [up,down,hi,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr z)]
    · simp [up,down,hi]
  simp [ne]

variable {κ : Type*} [Fintype κ] {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
    (W : WickSystem κ Ω) (Y : ∀ n, Ω n → ι → ℝ) (a : κ → ι → ℕ)

def mass (K : κ → κ → ℝ) (n : ℕ) (ω : Ω n) : ℝ :=
  ∑ i, ∑ j, K i j * (wick (a i) (Y n ω) * wick (a j) (Y n ω))

theorem mass_limit (K : κ → κ → ℝ) (inj : Function.Injective a)
    (h : ∀ i j, Raw W Y (a i+a j)) :
    Tendsto (fun n => W.mean n (mass Y a K n)) atTop (𝓝 (∑ i, K i i * multiFact (a i))) := by
  classical
  unfold mass
  simp only [sum_expectation,scale_expectation]
  apply tendsto_finsetSum
  intro i _
  have step := tendsto_finsetSum univ fun j _ =>
    (pair_limit W Y (a i) (a j) (h i j)).const_mul (K i j)
  simpa only [inj.eq_iff, mul_ite,mul_zero,sum_ite_eq,mem_univ,↓reduceIte] using step

/-- Independent bins are normalized by the square roots of multi-factorials.
The index set need only contain the occupations actually tested. -/
theorem wick_transfer (inj : Function.Injective a)
    (basis : ∀ n ω i, W.basis n ω i =
      wick (a i) (Y n ω) / Real.sqrt (multiFact (a i)))
    (h : ∀ i j, Raw W Y (a i+a j)) :
    W.WickPairing := by
  intro v
  let c := fun i => v i / Real.sqrt (multiFact (a i))
  have iden (n : ℕ) : W.energy v n = W.mean n (mass Y a (fun i j => c i * c j) n) := by
    unfold WickSystem.energy
    congr 1
    funext ω
    unfold WickSystem.amplitude mass
    rw [sq, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [basis,basis]
    unfold c
    ring
  have norm : ∑ i, c i * c i * multiFact (a i) = ∑ i, v i ^ 2 := by
    refine sum_congr rfl fun i _ => ?_
    have hm := multiFact_pos (a i)
    unfold c
    rw [← sq,div_pow, Real.sq_sqrt hm.le,div_mul_cancel₀ _ hm.ne']
  simp only [funext iden,← norm]
  exact mass_limit W Y a _ inj h

def inserted (K : ι → κ → κ → ℝ) (n : ℕ) (ω : Ω n) :=
  ∑ k, ∑ i, ∑ j, K k i j * (wick (a i) (Y n ω) * (Y n ω k * wick (a j) (Y n ω)))

def edgeSum (K : ι → κ → κ → ℝ) :=
  ∑ k, ∑ i, ∑ j, K k i j * edge (a i) (a j) k

/-- A symmetric translation coefficient counts each oriented edge twice. -/
theorem inserted_limit (K : ι → κ → κ → ℝ) (symm : ∀ k i j, K k i j = K k j i)
    (h : ∀ k i j, Raw W Y (a i+up k (a j))) :
    Tendsto (fun n => W.mean n (inserted Y a K n)) atTop (𝓝 (2 * edgeSum a K)) := by
  unfold inserted
  simp only [sum_expectation,scale_expectation]
  unfold edgeSum
  rw [mul_sum]
  apply tendsto_finsetSum
  intro k _
  have eq : 2 * (∑ i, ∑ j, K k i j * edge (a i) (a j) k) =
      ∑ i, ∑ j, K k i j * (edge (a i) (a j) k + edge (a j) (a i) k) := by
    simp only [mul_add,sum_add_distrib,two_mul]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [symm k j i]
  rw [eq]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  have hj := insertion_limit W Y (a i) (a j) k (h k i j)
  rw [edge_lower] at hj
  exact hj.const_mul _

theorem half_insertion (K : ι → κ → κ → ℝ) (symm : ∀ k i j, K k i j = K k j i)
    (h : ∀ k i j, Raw W Y (a i+up k (a j))) :
    Tendsto (fun n => W.mean n (fun ω => (1/2) * inserted Y a K n ω))
      atTop (𝓝 (edgeSum a K)) := by
  simp only [scale_expectation]
  have t := (inserted_limit W Y a K symm h).const_mul (1/2:ℝ)
  rw [← mul_assoc, show (1/2:ℝ)*2 = 1 by norm_num,one_mul] at t
  exact t

/-- Build the finite formula from raw moment convergence, the signed zero zone
and the explicit identity. The two arrays already include shape and bin weights.
No Wick or insertion-limit field is assumed. -/
def formulaOfRaw (T : Test κ) (M : κ → κ → ℝ) (K : ι → κ → κ → ℝ)
    (err Z : ∀ n, Ω n → ℝ)
    (inj : Function.Injective a)
    (basis : ∀ n ω i, W.basis n ω i = wick (a i) (Y n ω) / Real.sqrt (multiFact (a i)))
    (symm : ∀ k i j, K k i j = K k j i)
    (pair : ∀ i j, Raw W Y (a i+a j))
    (insert : ∀ k i j, Raw W Y (a i+up k (a j)))
    (hm : T.G = ∑ i, M i i * multiFact (a i))
    (he : T.E = edgeSum a K)
    (explicit : ∀ n ω, Z n ω = mass Y a M n ω/T.b + T.epsilon/2*(W.amplitude T.v n ω)^2 -
      inserted Y a K n ω + err n ω)
    (error : Tendsto (fun n => W.mean n (err n)) atTop (𝓝 0))
    (norm : ∀ n, W.mean n (fun _ => 1) = 1)
    (signed : ∀ i j, T.cost i*T.cost j < 1 → Tendsto (fun n => W.gram n i j) atTop (𝓝 0)) :
    Formula W T where
  mass := mass Y a M
  prime := fun n ω => (1/2) * inserted Y a K n ω
  error := err
  Z := Z
  explicitFormula := by intro n ω; rw [explicit]; ring
  errorLimit := error
  normalized := norm
  wick := wick_transfer W Y a inj basis pair
  massPairing := by rw [hm]; exact mass_limit W Y a M inj pair
  insertionPairing := by rw [he]; exact half_insertion W Y a K symm insert
  zone := signed

end
end Gaussian
end PoissonMaster

import PoissonMaster.WickTensor

/-! Finite-dimensional multiple Wiener integrals in occupation coordinates.
The coefficient of a symmetric kernel at a multi-index has multiplicity
n! / ∏ᵢ aᵢ!, both for the stochastic integral and for the tensor inner product. -/
namespace PoissonMaster
namespace Gaussian
open MeasureTheory Finset
noncomputable section
set_option maxHeartbeats 600000
variable {ι : Type*} [Fintype ι]

theorem bilinear_integral {α β : Type*} (s : Finset α) (t : Finset β)
    (a : α → ι → ℕ) (b : β → ι → ℕ) (F : α → ℝ) (G : β → ℝ) (L : (ι → ℝ) → ℝ)
    (h : ∀ p q : ι → ℕ, Integrable (fun x => wick p x * (L x * wick q x)) (law ι)) :
    (∫ x, (∑ i ∈ s, F i * wick (a i) x) * (L x * ∑ j ∈ t, G j * wick (b j) x) ∂law ι)
    = ∑ j ∈ t, ∑ i ∈ s, (F i * G j) * ∫ x, wick (a i) x * (L x * wick (b j) x) ∂law ι := by
  let u := fun j i (x : ι → ℝ) => (F i * G j) * (wick (a i) x * (L x * wick (b j) x))
  have hi (j : β) (i : α) : Integrable (u j i) (law ι) := (h (a i) (b j)).const_mul _
  calc
    _ = ∫ x, ∑ j ∈ t, ∑ i ∈ s, u j i x ∂law ι := by
      congr 1
      funext x
      simp only [mul_sum,sum_mul]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by unfold u; ring
    _ = _ := by
      rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun i _ => hi j i))]
      refine sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum _ (fun i _ => hi j i)]
      simp only [u, integral_const_mul]

variable [DecidableEq ι]

def multiple (n : ℕ) (F : (ι → ℕ) → ℝ) (x : ι → ℝ) :=
  ∑ a ∈ piAntidiag univ n, ((n.factorial : ℝ) / multiFact a * F a) * wick a x

def tensorPair (n : ℕ) (F G : (ι → ℕ) → ℝ) :=
  ∑ a ∈ piAntidiag univ n, (n.factorial : ℝ) / multiFact a * F a * G a

theorem multiple_pairing (n m : ℕ) (F G : (ι → ℕ) → ℝ) :
    (∫ x, multiple n F x * multiple m G x ∂law ι) =
      if n=m then (n.factorial:ℝ) * tensorPair n F G else 0 := by
  have h := bilinear_integral (piAntidiag univ n) (piAntidiag univ m)
    (id : (ι → ℕ) → _) id (fun a => (n.factorial:ℝ) / multiFact a * F a)
    (fun b => (m.factorial:ℝ) / multiFact b * G b) (fun _ => 1)
    (by simpa only [one_mul] using (wick_integrable (ι := ι)))
  simp only [id_eq,one_mul,wick_pairing,mul_ite,mul_zero,sum_ite_eq'] at h
  unfold multiple
  rw [h]
  by_cases he : n=m
  · subst m
    rw [ite_eq_left rfl,tensorPair,mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [ite_eq_left ha]
    have hp := multiFact_pos a
    field_simp
  · rw [ite_eq_right he]
    apply sum_eq_zero
    intro a ha
    exact ite_eq_right (fun h' => he ((mem_piAntidiag.mp h').1.symm.trans
      (mem_piAntidiag.mp ha).1))

theorem multiple_insertion (n : ℕ) (F G : (ι → ℕ) → ℝ) (k : ι) :
    (∫ x, multiple (n+1) F x * (x k * multiple n G x) ∂law ι) =
      ((n+1).factorial:ℝ) * tensorPair n (fun b => F (up k b)) G := by
  unfold multiple
  refine (bilinear_integral (piAntidiag univ (n+1)) (piAntidiag univ n)
    (id : (ι → ℕ) → _) id (fun a => ((n+1).factorial:ℝ) / multiFact a * F a)
    (fun b => (n.factorial:ℝ) / multiFact b * G b) (fun x => x k)
    (fun a b => insertion_integrable a b k)).trans ?_
  rw [tensorPair,mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have hb' := (mem_piAntidiag.mp hb).1
  have hu : up k b ∈ piAntidiag univ (n+1) := by simp [degree_up,hb']
  rw [sum_eq_single_of_mem (up k b) hu]
  · simp only [id_eq,insertion_up _ _ k (by rw [degree_up]; omega : (∑ i, b i) <
      ∑ i, up k b i), ↓reduceIte]
    have hp := multiFact_pos (up k b)
    have hq := multiFact_pos b
    field_simp
  · intro a ha ne
    have lt : (∑ i, b i) < ∑ i, a i := by rw [hb',(mem_piAntidiag.mp ha).1]; omega
    simp only [id_eq,insertion_up _ _ k lt,ite_eq_right ne,mul_zero]

/-- Both orientations of one edge of the factorial-normalized expansion. -/
theorem two_orientations (n : ℕ) (F G : (ι → ℕ) → ℝ) (k : ι) :
    (∫ x, multiple (n+1) F x * (x k * multiple n G x) ∂law ι) +
    (∫ x, multiple n G x * (x k * multiple (n+1) F x) ∂law ι) =
      2 * (((n+1).factorial:ℝ) * tensorPair n (fun b => F (up k b)) G) := by
  rw [← multiple_insertion, two_mul]
  congr 2
  funext x
  ring

end
end Gaussian
end PoissonMaster

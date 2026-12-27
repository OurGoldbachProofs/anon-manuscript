module
public import LorentzianMatroidExpansion.WalkDiscrepancy

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
open Finset
namespace LorentzianMatroidExpansion.Walk

variable {α : Type*} [Fintype α]

namespace Graph
variable (G : Graph α)

def Reach : ℕ → α → α → Prop :=
  Nat.rec (motive := fun _ => α → α → Prop) Eq
    (fun _ prev x y => prev x y ∨ ∃ z, 0 < G.w x z ∧ prev z y)

def iterate (f : α → ℝ) : ℕ → α → ℝ :=
  Nat.rec (motive := fun _ => α → ℝ) f (fun _ prev => G.step prev)

theorem iterate_zero (f : α → ℝ) : G.iterate f 0 = f := rfl

theorem iterate_succ (f : α → ℝ) (n : ℕ) :
    G.iterate f (n+1) = G.step (G.iterate f n) := rfl

theorem iterate_mixing {c : ℝ} (hs : G.TwoSided c) (hc : 0 ≤ c)
    {f : α → ℝ} (hf : G.total f = 0) (n : ℕ) :
    G.total (G.iterate f n) = 0 ∧
    G.inner (G.iterate f n) (G.iterate f n) ≤ c^(2*n) * G.inner f f := by
  induction n with
  | zero => simp [iterate_zero, hf]
  | succ n ih =>
    rw [iterate_succ, Nat.mul_succ, add_comm (2*n), pow_add, mul_assoc]
    exact ⟨(G.step_total _).trans ih.1, (G.contract hs hc ih.1).trans
      (mul_le_mul_of_nonneg_left ih.2 (sq_nonneg _))⟩

theorem degree_pos {x y : α} (h : 0 < G.w x y) : 0 < G.deg x :=
  lt_of_lt_of_le h (single_le_sum (fun z _ => G.nn x z) (mem_univ y))

theorem unreachable {x y : α} {n : ℕ} {a : ℝ} {f : α → ℝ}
    (hf : ∀ z, z ≠ y → f z = a) (hx : 0 < G.deg x) (hn : ¬ G.Reach n x y) :
    G.iterate f n x = a := by
  induction n generalizing x with
  | zero => exact hf x hn
  | succ n ih =>
    rw [iterate_succ, step, div_eq_iff hx.ne', deg, mul_sum]
    apply sum_congr rfl
    intro z _
    rcases (G.nn x z).eq_or_lt with hz | hz
    · simp [← hz]
    have hd := G.degree_pos (show 0 < G.w z x by rw [G.symm]; exact hz)
    have h' : ¬ G.Reach n z y := fun h => hn (Or.inr ⟨z, hz, h⟩)
    rw [ih hd h', mul_comm]

variable [DecidableEq α]

theorem reach_two_sided {c : ℝ} (hs : G.TwoSided c) (hc : 0 ≤ c)
    {x y : α} (hx : 0 < G.deg x) (hy : 0 < G.deg y) (n : ℕ)
    (hn : c^(2*n) * G.mass^2 < G.deg x * G.deg y) :
    G.Reach n x y := by
  by_contra hr
  have ht : 0 < G.mass := lt_of_lt_of_le hy
    (single_le_sum (fun z _ => G.deg_nn z) (mem_univ y))
  let f : α → ℝ := fun z => if z = y then 1 else 0
  have hm : G.total f = G.deg y := by simp [total, f]
  have hv : G.inner (G.center f) (G.center f) ≤ G.deg y := by
    rw [G.centered_norm ht]
    have h : G.inner f f = G.deg y := by simp [inner, f]
    exact sub_le_self _ (div_nonneg (sq_nonneg _) ht.le) |>.trans h.le
  have hx' : G.iterate (G.center f) n x = -(G.deg y / G.mass) :=
    G.unreachable (fun z hz => by simp [center, hm, f, hz]) hx hr
  have hi := (G.iterate_mixing hs hc (G.centered ht f) n).2
  have hk : G.deg x * G.iterate (G.center f) n x * G.iterate (G.center f) n x ≤
      c^(2*n) * G.deg y := by
    apply le_trans _ (hi.trans (mul_le_mul_of_nonneg_left hv (by positivity)))
    exact single_le_sum (f := fun z => G.deg z * G.iterate (G.center f) n z * G.iterate (G.center f) n z) (fun z _ => by
      rw [mul_assoc]
      exact mul_nonneg (G.deg_nn z) (mul_self_nonneg _)) (mem_univ x)
  rw [hx', mul_assoc, neg_mul_neg, ← sq, div_pow, ← mul_div_assoc] at hk
  have h := (div_le_iff₀ (sq_pos_of_pos ht)).mp hk
  linarith only [h, mul_lt_mul_of_pos_right hn hy]

/-- Half laziness converts a one-sided bound even for bipartite skeletons. -/
def lazyGraph : Graph α where
  w x y := (1/2) * (G.w x y + if x = y then G.deg x else 0)
  nn x y := by
    have hw := G.nn x y
    have hd := G.deg_nn x
    split <;> positivity
  symm x y := by
    by_cases h : x = y
    · rw [h]
    simp [G.symm x y, h, Ne.symm h]

theorem lazy_degree (x : α) : G.lazyGraph.deg x = G.deg x := by
  simp only [deg, lazyGraph, ← mul_sum, sum_add_distrib]
  simp
  ring

theorem lazy_mass : G.lazyGraph.mass = G.mass := by simp only [mass, G.lazy_degree]

theorem lazy_cross (f : α → ℝ) :
    G.lazyGraph.cross f f = (1/2) * (G.cross f f + G.inner f f) := by
  have h : G.inner f f = ∑ x, ∑ y, (if x = y then G.deg x else 0) * f x * f y := by
    simp [inner, ite_mul]
  rw [h]
  simp only [cross, lazyGraph, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem lazy_positive (f : α → ℝ) : 0 ≤ G.lazyGraph.cross f f := by
  have h : (∑ x, ∑ y, G.w x y * (f x)^2) = G.inner f f := by
    simp only [inner, deg, sum_mul, sq, mul_assoc]
  have k : (∑ x, ∑ y, G.w x y * (f y)^2) = G.inner f f := by
    rw [sum_comm, ← h]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [G.symm x y]
  have p : 0 ≤ ∑ x, ∑ y, G.w x y * (f x + f y)^2 :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (G.nn x y) (sq_nonneg _)
  simp only [show ∀ a b c : ℝ, a * (b+c)^2 = a*b^2 + a*c^2 + 2*(a*b*c) from
    fun a b c => by ring, sum_add_distrib, ← mul_sum, h, k] at p
  rw [G.lazy_cross, cross]
  linarith only [p]

theorem lazy_bound {c : ℝ} (hs : G.Spectral c) :
    G.lazyGraph.TwoSided ((1+c)/2) := by
  intro f hf
  simp only [total, G.lazy_degree] at hf
  have h := hs f
  rw [show G.total f = 0 from hf] at h
  rw [abs_of_nonneg (G.lazy_positive f), G.lazy_cross,
    show G.lazyGraph.inner f f = G.inner f f by simp only [inner, G.lazy_degree]]
  simp only [zero_pow (by decide : 2 ≠ 0), zero_div, mul_zero, add_zero] at h
  linarith only [h]

theorem from_lazy {x y : α} {n : ℕ} (h : G.lazyGraph.Reach n x y) : G.Reach n x y := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih =>
    rcases h with h | ⟨z, hz, hr⟩
    · exact Or.inl (ih h)
    by_cases e : x = z
    · subst z
      exact Or.inl (ih hr)
    refine Or.inr ⟨z, ?_, ih hr⟩
    simp only [lazyGraph, ite_eq_right e, add_zero] at hz
    exact pos_of_mul_pos_right hz (by norm_num)

/-- A diameter bound phrased as reachability in at most n steps. -/
theorem diameter {c : ℝ} (hs : G.Spectral c) (hc : -1 ≤ c)
    (n : ℕ) {m : ℝ} (hm : 0 < m)
    (hd : ∀ x, m ≤ G.deg x) (hn : ((1+c)/2)^(2*n) * G.mass^2 < m^2) (x y : α) :
    G.Reach n x y := by
  apply G.from_lazy
  apply G.lazyGraph.reach_two_sided (G.lazy_bound hs) (by linarith)
  · rw [G.lazy_degree]
    exact hm.trans_le (hd x)
  · rw [G.lazy_degree]
    exact hm.trans_le (hd y)
  rw [G.lazy_mass, G.lazy_degree, G.lazy_degree]
  exact hn.trans_le (by rw [sq]; exact mul_le_mul (hd x) (hd y) hm.le (hm.trans_le (hd x)).le)

end Graph
end LorentzianMatroidExpansion.Walk

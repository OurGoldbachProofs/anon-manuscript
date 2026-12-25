import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! A weighted monomial splits into equal weight factors of degree g · g!.
No bound on the number of generators of any one weight is needed. -/
namespace WeightedGeneration

variable {ι : Type*} {g : ℕ}

theorem take_sum (s : Finset ι) (a : ι → ℕ) {n : ℕ} (h : n ≤ ∑ i ∈ s, a i) :
    ∃ c : ι → ℕ, (∀ i, c i ≤ a i) ∧ ∑ i ∈ s, c i = n := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    simp only [Finset.sum_empty, Nat.le_zero] at h
    exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp [h]⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at h
    obtain ⟨c, hc, he⟩ := ih (n := n - a i) (by omega)
    refine ⟨fun j => if j = i then min n (a i) else c j, ?_, ?_⟩
    · intro j
      dsimp only
      split
      · subst j; exact min_le_right _ _
      · exact hc j
    rw [Finset.sum_insert hi, ite_eq_left rfl]
    have hf : (∑ j ∈ s, if j = i then min n (a i) else c j) = ∑ j ∈ s, c j := by
      apply Finset.sum_congr rfl
      intro j hj
      exact ite_eq_right (fun heq : j = i => hi (heq ▸ hj))
    rw [hf, he]
    omega

def size (g : ℕ) := g * g.factorial

def total (n : Fin g → ℕ) : ℕ := ∑ i, (i.val + 1) * n i

def pack (i : Fin g) : ℕ := g.factorial / (i.val + 1)

theorem weight_pack (i : Fin g) : (i.val + 1) * pack i = g.factorial :=
  Nat.mul_div_cancel' (Nat.dvd_factorial (Nat.succ_pos _) i.isLt)

theorem pack_pos (i : Fin g) : 0 < pack i := by
  have h := g.factorial_pos
  rw [← weight_pack i] at h
  exact Nat.pos_of_mul_pos_left h

/-- The uncovered residues across the g different weights have total
weight strictly below g times g factorial. -/
theorem residues_lt (hg : 0 < g) (n : Fin g → ℕ) :
    total (fun i => n i % pack i) < size g := by
  have h : (∑ i : Fin g, (i.val + 1) * (n i % pack i)) < ∑ _ : Fin g, g.factorial := by
    apply Finset.sum_lt_sum_of_nonempty ⟨⟨0, hg⟩, Finset.mem_univ _⟩
    intro i _
    exact (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (pack_pos i)) (Nat.succ_pos _)).trans_eq
      (weight_pack i)
  simpa [total, size] using h

theorem total_packs (c : Fin g → ℕ) :
    total (fun i => pack i * c i) = g.factorial * ∑ i, c i := by
  simp only [total, ← mul_assoc, weight_pack, Finset.mul_sum]

theorem pack_identity (n : Fin g → ℕ) :
    total n = total (fun i => n i % pack i) + g.factorial * ∑ i, n i / pack i := by
  rw [← total_packs (fun i => n i / pack i)]
  unfold total
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_add, Nat.mod_add_div]

/-- Reserve exactly j batches of g full packs for the remaining factors.
The complementary factor contains all residues. -/
theorem reserve (hg : 0 < g) (n : Fin g → ℕ) {j : ℕ}
    (he : total n = (j + 1) * size g) :
    ∃ c : Fin g → ℕ, (∀ i, c i ≤ n i) ∧ total c = j * size g := by
  have hp : j * g ≤ ∑ i, n i / pack i := by
    apply Nat.le_of_mul_le_mul_left _ g.factorial_pos
    have h := pack_identity n
    have hr := residues_lt hg n
    rw [add_mul, one_mul] at he
    rw [show g.factorial * (j * g) = j * size g by unfold size; ring]
    omega
  obtain ⟨c, hc, hsum⟩ := take_sum Finset.univ (fun i => n i / pack i) hp
  refine ⟨fun i => pack i * c i, fun i => ?_, ?_⟩
  · exact (Nat.mul_le_mul_left _ (hc i)).trans (Nat.mul_div_le _ _)
  · rw [total_packs, hsum]
    unfold size
    ring

section Generators
variable [Fintype ι]

def degree (w n : ι → ℕ) : ℕ := ∑ i, w i * n i

def grouped (b : ι → Fin g) (n : ι → ℕ) (r : Fin g) : ℕ := ∑ i with b i = r, n i

theorem grouped_degree (b : ι → Fin g) (n : ι → ℕ) :
    total (grouped b n) = degree (fun i => (b i).val + 1) n := by
  unfold total grouped degree
  simp_rw [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp

theorem ungroup (b : ι → Fin g) (n : ι → ℕ) (c : Fin g → ℕ)
    (hc : ∀ r, c r ≤ grouped b n r) :
    ∃ q : ι → ℕ, (∀ i, q i ≤ n i) ∧ grouped b q = c := by
  choose u hu he using fun r => take_sum (Finset.univ.filter fun i => b i = r) n (hc r)
  refine ⟨fun i => u (b i) i, fun i => hu (b i) i, ?_⟩
  funext r
  rw [← he r]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [(Finset.mem_filter.mp hi).2]

theorem peel (hg : 0 < g) {w : ι → ℕ} (hw : ∀ i, 0 < w i ∧ w i ≤ g)
    (n : ι → ℕ) {j : ℕ} (he : degree w n = (j + 1) * size g) :
    ∃ p q : ι → ℕ, degree w p = size g ∧ degree w q = j * size g ∧
      ∀ i, p i + q i = n i := by
  let b : ι → Fin g := fun i => ⟨w i - 1, by have := hw i; omega⟩
  have ht (a : ι → ℕ) : total (grouped b a) = degree w a := by
    rw [grouped_degree]
    have hb : (fun i => (b i).val + 1) = w := by
      funext i
      dsimp [b]
      exact Nat.sub_add_cancel (hw i).1
    rw [hb]
  obtain ⟨c, hc, hd⟩ := reserve hg (grouped b n) ((ht n).trans he)
  obtain ⟨q, hq, hgroup⟩ := ungroup b n c hc
  have hdq : degree w q = j * size g := by rw [← ht, hgroup, hd]
  let p := fun i => n i - q i
  have hpq (i : ι) : p i + q i = n i := Nat.sub_add_cancel (hq i)
  refine ⟨p, q, ?_, hdq, hpq⟩
  have h : degree w p + degree w q = degree w n := by
    unfold degree
    rw [← Finset.sum_add_distrib]
    simp only [← mul_add, hpq]
  rw [add_mul, one_mul] at he
  omega

/-- Exact conservation of every exponent in a decomposition into j
monomials of weight g · g!. Includes the empty product. -/
theorem split (hg : 0 < g) {w : ι → ℕ} (hw : ∀ i, 0 < w i ∧ w i ≤ g)
    (n : ι → ℕ) {j : ℕ} (he : degree w n = j * size g) :
    ∃ a : Fin j → ι → ℕ, (∀ r, degree w (a r) = size g) ∧ ∀ i, ∑ r, a r i = n i := by
  induction j generalizing n with
  | zero =>
    refine ⟨fun _ _ => 0, fun r => Fin.elim0 r, ?_⟩
    intro i
    have h : w i * n i ≤ degree w n :=
      Finset.single_le_sum (f := fun i => w i * n i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [he, zero_mul] at h
    have hi := hw i
    have hn : n i = 0 := by
      by_contra! hne
      exact (Nat.mul_pos hi.1 (Nat.pos_of_ne_zero hne)).not_ge h
    simp [hn]
  | succ j ih =>
    obtain ⟨p, q, hp, hq, hpq⟩ := peel hg hw n he
    obtain ⟨a, ha, hs⟩ := ih q hq
    refine ⟨Fin.cons p a, ?_, ?_⟩
    · intro r
      cases r using Fin.cases with
      | zero => simpa using hp
      | succ r => simpa using ha r
    · intro i
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hs, hpq]

theorem monomial {M : Type*} [CommMonoid M] (x : ι → M) (hg : 0 < g)
    {w : ι → ℕ} (hw : ∀ i, 0 < w i ∧ w i ≤ g) (n : ι → ℕ)
    {j : ℕ} (he : degree w n = j * size g) :
    ∃ a : Fin j → ι → ℕ, (∀ r, degree w (a r) = size g) ∧
      (∏ i, x i ^ n i) = ∏ r, ∏ i, x i ^ a r i := by
  obtain ⟨a, ha, hs⟩ := split hg hw n he
  refine ⟨a, ha, ?_⟩
  rw [Finset.prod_comm]
  simp_rw [Finset.prod_pow_eq_pow_sum, hs]
end Generators

#print axioms take_sum
#print axioms weight_pack
#print axioms pack_pos
#print axioms residues_lt
#print axioms total_packs
#print axioms pack_identity
#print axioms reserve
#print axioms grouped_degree
#print axioms ungroup
#print axioms peel
#print axioms split
#print axioms monomial
end WeightedGeneration

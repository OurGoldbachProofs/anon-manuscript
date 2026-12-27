module

public import InterlacingAndEntropy.SpectralCube
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Spectral
open Matrix Module Finset WithLp


open InterlacingAndEntropy.Cube

/-- The q-ary Hamming graph. -/
def hamming (n q : ℕ) : SimpleGraph (Fin n → Fin q) where
  Adj x y := ∃! i, x i ≠ y i
  symm := ⟨fun x y h => by simpa only [ne_comm] using h⟩
  loopless := ⟨fun _ h => by obtain ⟨i, hi, _⟩ := h; exact hi rfl⟩

instance hammingDec (n q : ℕ) : DecidableRel (hamming n q).Adj := fun _ _ =>
  Classical.propDecidable _

variable {n q : ℕ}
abbrev Word (n q : ℕ) := Fin n → Fin q

def omitBit (i : Fin n) (x : Word n q) : {j : Fin n // j ≠ i} → Fin q := fun j => x j

theorem omitBit_iff (x y : Word n q) (i : Fin n) :
    omitBit i y = omitBit i x ↔ ∀ j, x j ≠ y j → j = i := by
  constructor
  · intro h j hj
    by_contra hne
    exact hj (congrFun h ⟨j, hne⟩).symm
  · intro h
    funext j
    exact (not_ne_iff.mp fun hne => j.property (h j hne)).symm

theorem omitBit_diagonal (x y : Word n q) :
    ∑ i : Fin n, (if omitBit i y = omitBit i x then 1 else 0) =
      (if x = y then n else 0) + (if (hamming n q).Adj x y then 1 else 0) := by
  by_cases he : x = y
  · subst y
    simp
  rw [ite_eq_right he, zero_add]
  by_cases ha : (hamming n q).Adj x y
  · rw [ite_eq_left ha]
    obtain ⟨i, hi, hu⟩ := ha
    rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hj =>
      ite_eq_right (fun h => hj (((omitBit_iff x y j).mp h) i hi).symm))]
    exact ite_eq_left ((omitBit_iff x y i).mpr hu)
  · rw [ite_eq_right ha]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp he
    apply sum_eq_zero
    intro i _
    apply ite_eq_right
    intro hi
    have hu := (omitBit_iff x y i).mp hi
    exact ha ⟨j, hj, fun k hk => (hu k hk).trans (hu j hj).symm⟩

def lineSize (s : Finset (Word n q)) (i : Fin n) (x : Word n q) : ℕ :=
  #{y ∈ s | omitBit i y = omitBit i x}

theorem degree_lines (s : Finset (Word n q)) (x : ↥s) :
    ∑ i, lineSize s i x = n + ((hamming n q).induce (s : Set (Word n q))).degree x := by
  have hd : ((hamming n q).induce (s : Set (Word n q))).degree x =
      ∑ y ∈ s, if (hamming n q).Adj x y then 1 else 0 := by
    rw [← sum_coe_sort s, ← SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.neighborFinset_eq_filter, card_filter]
    rfl
  simp only [lineSize, card_filter]
  rw [sum_comm]
  simp only [omitBit_diagonal, sum_add_distrib, hd, sum_ite_eq, x.property, ↓reduceIte]

theorem line_pairs (s : Finset (Word n q)) (i : Fin n) :
    #s ^ 2 ≤ q ^ (n-1) * ∑ x ∈ s, lineSize s i x := by
  let f := @omitBit n q i
  let c := fun t => #{x ∈ s | f x = t}
  have hc : ∑ t, c t = #s := by
    unfold c
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  have h2 : ∑ t, c t ^ 2 = ∑ x ∈ s, lineSize s i x := by
    have h := sum_fiberwise' s f c
    simp only [sum_const, smul_eq_mul] at h
    simpa only [c, sq, lineSize, f] using h
  have he : Fintype.card ({j : Fin n // j ≠ i} → Fin q) = q^(n-1) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl (· = i),
      Fintype.card_subtype_eq, Fintype.card_fin]
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ => 1) c
  simpa only [one_mul, one_pow, sum_const, card_univ, smul_eq_mul, mul_one, hc, h2, he] using h

/-- A density-sensitive lower bound from counting pairs in coordinate lines. -/
theorem hamming_density (s : Finset (Word n q)) :
    n * #s ≤ q ^ (n-1) * (n + ((hamming n q).induce (s : Set (Word n q))).maxDegree) := by
  by_cases hs : #s = 0
  · simp [hs]
  let H := (hamming n q).induce (s : Set (Word n q))
  apply le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hs)
  calc
    _ = ∑ _i : Fin n, #s ^ 2 := by simp [sq, mul_assoc]
    _ ≤ ∑ i : Fin n, q^(n-1) * ∑ x ∈ s, lineSize s i x := sum_le_sum fun i _ => line_pairs s i
    _ = q^(n-1) * ∑ x ∈ s, ∑ i : Fin n, lineSize s i x := by rw [← mul_sum, sum_comm]
    _ ≤ q^(n-1) * ∑ _x ∈ s, (n + H.maxDegree) := by
      apply Nat.mul_le_mul_left
      apply sum_le_sum
      intro x hx
      rw [degree_lines s ⟨x, hx⟩]
      exact Nat.add_le_add_left (H.degree_le_maxDegree _) n
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm #s, mul_assoc]

theorem hamming_linear (hn : 0 < n) (s : Finset (Word n q)) (h : q^n < 2 * #s) :
    n * q < 2 * (n + ((hamming n q).induce (s : Set (Word n q))).maxDegree) := by
  apply lt_of_mul_lt_mul_left (a := q^(n-1)) _ (Nat.zero_le _)
  calc
    _ = n * q^n := by
      rw [← mul_assoc, mul_comm _ n, mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]
    _ < n * (2 * #s) := Nat.mul_lt_mul_of_pos_left h hn
    _ = 2 * (n * #s) := by ring
    _ ≤ _ := by rw [mul_left_comm (q^(n-1))]; exact Nat.mul_le_mul_left 2 (hamming_density s)

end InterlacingAndEntropy.Spectral

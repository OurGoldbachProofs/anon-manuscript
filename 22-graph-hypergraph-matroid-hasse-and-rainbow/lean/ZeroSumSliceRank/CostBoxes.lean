module
public import ZeroSumSliceRank.DiagonalContraction

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Finset
namespace ZeroSumSliceRank

variable {I N A K J : Type*} [Fintype I] [Fintype N] [DecidableEq N] [Field K]

def boxWords (d : N → ℕ) (t : ℕ) : Finset (N → ℕ) :=
  (Fintype.piFinset fun j => range (d j + 1)).filter fun e => ∑ j, e j ≤ t

def budget (d : N → ℕ) (t : I → ℕ) : ℕ := ∑ i, (boxWords d (t i)).card

theorem choose_axis (d : N → ℕ) (t : I → ℕ)
    (ht : (∑ j, d j) < ∑ i, (t i + 1))
    (e : N → I → ℕ) (he : ∀ j, (∑ i, e j i) ≤ d j) :
    ∃ i, (fun j => e j i) ∈ boxWords d (t i) := by
  have h : ∃ i, ∑ j, e j i ≤ t i := by
    by_contra! h
    have a := sum_le_sum (s := univ) (fun i _ => Nat.succ_le_of_lt (h i))
    rw [sum_comm] at a
    exact ht.not_ge (a.trans (sum_le_sum fun j _ => he j))
  obtain ⟨i, hi⟩ := h
  refine ⟨i, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => mem_range.mpr ?_, hi⟩⟩
  exact Nat.lt_succ_of_le ((single_le_sum (f := e j) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
    (he j))

theorem group_by_axis [DecidableEq I] (hi : 1 < Fintype.card I)
    (d : N → ℕ) (t : I → ℕ) (D : Finset A) (s : Finset J)
    (a : J → (Σ _ : I, N → ℕ)) (ha : ∀ j ∈ s, (a j).2 ∈ boxWords d (t (a j).1))
    (B : I → (N → ℕ) → A → K) (U : J → (I → A) → K)
    (hu : ∀ j ∈ s, ∀ x z, U j (Function.update x (a j).1 z) = U j x)
    (hd : PureDiagonal univ D (fun x => ∑ j ∈ s, B (a j).1 (a j).2 (x (a j).1) * U j x)) :
    D.card ≤ budget d t := by
  classical
  let L := univ.sigma fun i => boxWords d (t i)
  let g := fun (v : Σ _ : I, N → ℕ) (x : I → A) => ∑ j ∈ s with a j = v, U j x
  let f := fun (v : Σ _ : I, N → ℕ) (x : I → A) => B v.1 v.2 (x v.1) * g v x
  have count : budget d t = L.card := by simp [L, budget]
  rw [count]
  apply tao hi (field_chain K) D L f
  · intro v _
    refine ⟨v.1, B v.1 v.2, g v, ?_, fun _ => rfl⟩
    intro x z
    apply sum_congr rfl
    intro j hj
    obtain ⟨hj', rfl⟩ := mem_filter.mp hj
    exact hu j hj' x z
  have map : ∀ j ∈ s, a j ∈ L := fun j hj => mem_sigma.mpr ⟨mem_univ _, ha j hj⟩
  convert hd using 1
  funext x
  rw [← sum_fiberwise_of_maps_to map]
  apply sum_congr rfl
  intro v _
  unfold f g
  rw [mul_sum]
  exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]

theorem monomial_bound [DecidableEq I] (hi : 1 < Fintype.card I)
    (d : N → ℕ) (t : I → ℕ) (ht : (∑ j, d j) < ∑ i, (t i + 1))
    (D : Finset A) (s : Finset J) (c : J → K)
    (B : I → (N → ℕ) → A → K) (e : J → N → I → ℕ)
    (he : ∀ j ∈ s, ∀ n, (∑ i, e j n i) ≤ d n)
    (hd : PureDiagonal univ D (fun x => ∑ j ∈ s, c j *
      ∏ i, B i (fun n => e j n i) (x i))) : D.card ≤ budget d t := by
  classical
  let : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  choose! k hk using fun j hj => choose_axis d t ht (e j) (he j hj)
  let U := fun j (x : I → A) => c j * ∏ i ∈ univ.erase (k j), B i (fun n => e j n i) (x i)
  apply group_by_axis hi d t D s (fun j => ⟨k j, fun n => e j n (k j)⟩) hk B U
  · intro j _ x z
    dsimp [U]
    congr 1
    apply prod_congr rfl
    intro i h
    rw [Function.update_of_ne (mem_erase.mp h).1]
  convert hd using 1
  funext x
  apply sum_congr rfl
  intro j _
  dsimp [U]
  rw [mul_left_comm, mul_prod_erase _ (fun i => B i (fun n => e j n i) (x i)) (mem_univ (k j))]

end ZeroSumSliceRank

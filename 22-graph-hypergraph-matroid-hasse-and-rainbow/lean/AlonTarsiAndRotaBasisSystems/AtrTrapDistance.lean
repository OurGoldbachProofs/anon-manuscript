import Mathlib.LinearAlgebra.Determinant
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Equiv.Basic

/-!
# Sharp row distance of a failed greedy arrangement

Replace the zeroth column of a cyclic Latin square of coordinate vectors by
copies of the all-ones vector. All rows and the other columns remain bases.
Every repair moves the zeroth entry in at least `n-1` rows. A near transversal
in the cyclic square attains this bound with one transposition per such row.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Atr.Distance


variable {J K : Type*} [Field K] [Fintype J]

def Full (K : Type*) [Field K] (v : J → J → K) : Prop :=
  LinearIndependent K v ∧ Submodule.span K (Set.range v) = ⊤

theorem full_of_independent [Nonempty J] {v : J → J → K}
    (h : LinearIndependent K v) : Full K v :=
  ⟨h, h.span_eq_top_of_card_eq_finrank (Module.finrank_pi K).symm⟩

variable [DecidableEq J]

/-- Distinct coordinate vectors with one position reserved for a common vector. -/
noncomputable def replaced (K : Type*) [Field K] (d : J) (f : J → J) : J → J → K :=
  fun i => if i = d then (fun _ => 1) else Pi.basisFun K J (f i)

theorem full_replaced (K : Type*) [Field K] (d : J) (f : J → J)
    (h : ∀ i, i ≠ d → ∀ j, j ≠ d → f i = f j → i = j) :
    Full K (replaced K d f) := by
  have inst : Nonempty J := ⟨d⟩
  have hex : ∃ m, ∀ i, i ≠ d → f i ≠ m := by
    by_contra hn
    push Not at hn
    have hs : Function.Surjective f := fun y =>
      let ⟨i, _, hi⟩ := hn y
      ⟨i, hi⟩
    obtain ⟨i, hi, he⟩ := hn (f d)
    exact hi (Finite.injective_iff_surjective.mpr hs he)
  obtain ⟨m, hm⟩ := hex
  apply full_of_independent
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have eval (t : J) : (∑ j, g j * replaced K d f j t) = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hg t
  have hd : g d = 0 := by
    have he := eval m
    rw [Finset.sum_eq_single_of_mem d (Finset.mem_univ _)] at he
    · simpa [replaced] using he
    · intro j _ hj
      simp [replaced, hj, Pi.basisFun_apply, (hm j hj).symm]
  by_cases hi : i = d
  · exact hi.symm ▸ hd
  have he := eval (f i)
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at he
  · simpa [replaced, hi, Pi.basisFun_apply] using he
  · intro j _ hj
    by_cases hjd : j = d
    · simp [hjd, hd]
    · have hn : f i ≠ f j := fun e => hj (h i hi j hjd e).symm
      simp [replaced, hjd, Pi.basisFun_apply, hn]

variable [AddCommGroup J]

noncomputable def table (K : Type*) [Field K] (i : J) : J → J → K :=
  replaced K 0 (fun j => i + j)

theorem rows (K : Type*) [Field K] (i : J) : Full K (table K i) :=
  full_replaced K 0 _ (fun _ _ _ _ e => add_left_cancel e)

theorem greedy (K : Type*) [Field K] (j : J) (hj : j ≠ 0) :
    Full K (fun i => table K i j) := by
  apply full_of_independent
  have h := (Pi.basisFun K J).linearIndependent.comp (Equiv.addRight j)
    (Equiv.addRight j).injective
  simpa [table, replaced, hj, Function.comp_def] using h

def moves (σ : J → Equiv.Perm J) : ℕ := (Finset.univ.filter fun i => σ i 0 ≠ 0).card

theorem lower_bound (K : Type*) [Field K] (σ : J → Equiv.Perm J)
    (h : LinearIndependent K (fun i => table K i (σ i 0))) :
    Fintype.card J - 1 ≤ moves σ := by
  have ht : (Finset.univ.filter fun i => σ i 0 = 0).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    apply h.injective
    simp [table, replaced, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]
  have hh := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => σ i 0 = 0)
  rw [Finset.card_univ] at hh
  unfold moves Ne
  omega

theorem repair (K : Type*) [Field K] (p : Equiv.Perm J) (hp : p 0 = 0)
    (h : ∀ i, i ≠ 0 → ∀ j, j ≠ 0 → i + p i = j + p j → i = j) (j : J) :
    Full K (fun i => table K i (Equiv.swap 0 (p i) j)) := by
  by_cases hj : j = 0
  · subst j
    have he : (fun i => table K i (Equiv.swap 0 (p i) 0)) =
        replaced K 0 (fun i => i + p i) := by
      funext i
      have hi : p i = 0 ↔ i = 0 := by rw [← hp, Equiv.apply_eq_iff_eq, hp]
      simp [table, replaced, hi]
    rw [he]
    exact full_replaced K 0 _ h
  have he : (fun i => table K i (Equiv.swap 0 (p i) j)) =
      replaced K (p.symm j) (fun i => i + j) := by
    funext i
    by_cases hi : i = p.symm j
    · subst i
      simp [table, replaced]
    · have hi' : j ≠ p i := fun e => hi ((p.eq_symm_apply).mpr e.symm)
      simp [table, replaced, Equiv.swap_apply_of_ne_of_ne hj hi', hi, hj]
  rw [he]
  exact full_replaced K _ _ (fun _ _ _ _ e => add_right_cancel e)

theorem move_count (p : Equiv.Perm J) (hp : p 0 = 0) :
    moves (fun i => Equiv.swap 0 (p i)) = Fintype.card J - 1 := by
  have he (i : J) : p i = 0 ↔ i = 0 := by rw [← hp, Equiv.apply_eq_iff_eq, hp]
  unfold moves
  simp only [Equiv.swap_apply_left, Ne, he]
  rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

/-- For odd order take the ordinary diagonal. For even order rotate the nonzero
indices by half the order minus one. The two halves then have opposite parities
in their lists of cyclic sums. -/
def mate (n : ℕ) (i : Fin (n+1)) : Fin (n+1) :=
  if n % 2 = 0 then i
  else if i = 0 then 0
  else if h : i.val ≤ (n+1) / 2 then ⟨i.val + (n+1) / 2 - 1, by omega⟩
  else ⟨i.val - (n+1) / 2, by omega⟩

theorem mate_zero (n : ℕ) : mate n 0 = 0 := by simp [mate]

theorem mate_val (n : ℕ) (i : Fin (n+1)) :
    (mate n i).val = if n % 2 = 0 then i.val else if i.val = 0 then 0
      else if i.val ≤ (n+1)/2 then i.val + (n+1)/2 - 1 else i.val - (n+1)/2 := by
  by_cases hi : i = 0
  · subst i
    simp [mate]
  have h : i.val ≠ 0 := Fin.val_ne_of_ne hi
  simp only [mate, hi, h, ↓reduceIte]
  split_ifs <;> rfl

theorem mate_injective (n : ℕ) : Function.Injective (mate n) := by
  intro i j h
  have he := congrArg Fin.val h
  rw [mate_val, mate_val] at he
  apply Fin.ext
  split_ifs at he <;> omega

theorem mate_sum (n : ℕ) (i : Fin (n+1)) (hi : i ≠ 0)
    (j : Fin (n+1)) (hj : j ≠ 0) (h : i + mate n i = j + mate n j) : i = j := by
  have he := congrArg Fin.val h
  rw [Fin.val_add_eq_ite, Fin.val_add_eq_ite] at he
  have hi' : i.val ≠ 0 := Fin.val_ne_of_ne hi
  have hj' : j.val ≠ 0 := Fin.val_ne_of_ne hj
  simp only [mate_val, hi', hj', ↓reduceIte] at he
  apply Fin.ext
  split_ifs at he <;> omega

/-- Every positive rank over every field has a greedy instance at exact distance
one less than the rank, counted by rows moving their residual entry. -/
theorem sharp (K : Type*) [Field K] (n : ℕ) :
    (∀ i : Fin (n+1), Full K (table K i)) ∧
    (∀ j : Fin (n+1), j ≠ 0 → Full K (fun i => table K i j)) ∧
    (∀ σ : Fin (n+1) → Equiv.Perm (Fin (n+1)),
      LinearIndependent K (fun i => table K i (σ i 0)) → n ≤ moves σ) ∧
    ∃ p : Equiv.Perm (Fin (n+1)), moves (fun i => Equiv.swap 0 (p i)) = n ∧
      ∀ j, Full K (fun i => table K i (Equiv.swap 0 (p i) j)) := by
  let p := Equiv.ofBijective (mate n)
    ⟨mate_injective n, Finite.injective_iff_surjective.mp (mate_injective n)⟩
  have hp : p 0 = 0 := mate_zero n
  refine ⟨rows K, greedy K, fun σ h => ?_, p, ?_, repair K p hp (mate_sum n)⟩
  · simpa using lower_bound K σ h
  · simpa using move_count p hp

end Atr.Distance

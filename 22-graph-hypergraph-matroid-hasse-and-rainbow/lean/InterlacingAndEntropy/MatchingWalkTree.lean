module
public import InterlacingAndEntropy.MatchingInterlace

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Matching
open Finset Polynomial
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)

/-- A finite rooted tree, with children distinguished by their next labels.
A branch consists of consecutive choices from the indicated child sets. -/
inductive WalkTree (V : Type)
  | node (v : V) (S : Finset V) (next : (u : V) → u ∈ S → WalkTree V)

/-- Iterate vertex removal. The legal next labels are precisely the
neighbors still present. The current vertex is never available again. -/
def walks (S : Finset V) : (v : V) → v ∈ S → WalkTree V :=
  S.strongInductionOn (p := fun S => (v : V) → v ∈ S → WalkTree V)
    fun S ih v hv => .node v (nbr G S v) (fun u hu =>
      ih _ (erase_ssubset hv) u (adjacent_mem G hu))

theorem walks_node (S : Finset V) (v : V) (hv : v ∈ S) :
    walks G S v hv = .node v (nbr G S v) (fun u hu =>
      walks G (S.erase v) u (adjacent_mem G hu)) := by
  unfold walks
  rw [strongInductionOn_eq]

/-- A parent edge already occupies one unit at each non-root vertex. -/
def fits (d : ℕ) : WalkTree V → ℕ → Prop :=
  WalkTree.rec (motive := fun _ => ℕ → Prop)
    (fun _ S _ ih k => S.card + k ≤ d ∧ ∀ v hv, ih v hv 1)

theorem bounded_walks (d : ℕ) (S : Finset V) (v : V) (hv : v ∈ S) (k : ℕ)
    (hd : ∀ u ∈ S, (nbr G S u).card ≤ d) (hk : (nbr G S v).card + k ≤ d) :
    fits d (walks G S v hv) k := by
  induction S using Finset.strongInductionOn generalizing v k with
  | _ S ih =>
    rw [walks_node]
    refine ⟨hk, ?_⟩
    intro u hu
    have hm := adjacent_mem G hu
    exact ih _ (erase_ssubset hv) u hm 1
      (fun i hi => (degree_mono G (erase_subset _ _) i).trans (hd i (mem_of_mem_erase hi)))
      ((degree_drop G hv hu).trans_le (hd u (mem_of_mem_erase hm)))

/-- Two matching states. The first allows any matching, the second
deletes the root. In the first state the root is either unmatched
or matched to one chosen child, thereby deleting that child's root. -/
def treeValues {R : Type} [CommRing R] (x : R) : WalkTree V → R × R :=
  WalkTree.rec (motive := fun _ => R × R) fun _ S _ ih =>
    let c := fun u => if hu : u ∈ S then ih u hu else (1,1)
    let p := fun u => (c u).1
    let q := fun u => (c u).2
    let free := ∏ u ∈ S, p u
    (x * free - ∑ u ∈ S, q u * ∏ i ∈ S.erase u, p i, free)

variable {S : Finset V} {v : V} {R : Type} [CommRing R]

def branch (S : Finset V) (x : R) (v : V) :=
  if hv : v ∈ S then treeValues x (walks G S v hv) else (1,1)

theorem walk_step (hv : v ∈ S) (x : R) :
    branch G S x v =
      let p := fun u => (branch G (S.erase v) x u).1
      let q := fun u => (branch G (S.erase v) x u).2
      let free := ∏ u ∈ nbr G S v, p u
      (x * free - ∑ u ∈ nbr G S v, q u * ∏ i ∈ (nbr G S v).erase u, p i, free) := by
  rw [branch,dite_eq_left hv,walks_node]
  let c := fun u => if hu : u ∈ nbr G S v then
    treeValues x (walks G (S.erase v) u (adjacent_mem G hu)) else (1,1)
  have he : ∀ u ∈ nbr G S v, c u = branch G (S.erase v) x u := by
    intro u hu
    simp [c,hu,branch,adjacent_mem G hu]
  have hp (T : Finset V) (hT : T ⊆ nbr G S v) :
      ∏ u ∈ T, (c u).1 = ∏ u ∈ T, (branch G (S.erase v) x u).1 := by
    apply prod_congr rfl fun u hu => congrArg Prod.fst (he u (hT hu))
  have hq : ∑ u ∈ nbr G S v, (c u).2 * ∏ i ∈ (nbr G S v).erase u, (c i).1 =
      ∑ u ∈ nbr G S v, (branch G (S.erase v) x u).2 *
        ∏ i ∈ (nbr G S v).erase u, (branch G (S.erase v) x i).1 := by
    apply sum_congr rfl
    intro u hu
    rw [he u hu,hp _ (erase_subset _ _)]
  dsimp only
  rw [← hp _ (Subset.refl _),← hq]
  rfl

/-- Godsil's quotient identity without dividing out common roots. -/
theorem cross_tree (hv : v ∈ S) (x : R) :
    (branch G S x v).1 * value G (S.erase v) x =
      value G S x * (branch G S x v).2 := by
  induction S using Finset.strongInductionOn generalizing v with
  | _ S ih =>
    rw [walk_step G hv, deletion G hv]
    dsimp only
    rw [sub_mul, sub_mul, mul_right_comm x, sum_mul, sum_mul]
    congr 1
    apply sum_congr rfl
    intro u hu
    have hi := ih _ (erase_ssubset hv) (adjacent_mem G hu)
    rw [mul_right_comm, mul_comm _ (value _ _ _), ← hi,
      ← mul_prod_erase _ (fun i => (branch G (S.erase v) x i).1) hu]
    ring

/-- Exterior growth by induction on a rooted tree. -/
theorem tree_exterior {d : ℕ} {r : ℝ} {z : ℂ} (hr : 0 < r)
    (h₀ : (d : ℝ) < ‖z‖ * r) (h₁ : ((d - 1 : ℕ) : ℝ) + r^2 < ‖z‖ * r)
    (T : WalkTree V) (k : ℕ) (h : fits d T k) :
    (treeValues z T).1 ≠ 0 ∧ (treeValues z T).2 ≠ 0 ∧
    (0 < k → r < ‖(treeValues z T).1 / (treeValues z T).2‖) := by
  induction T generalizing k with
  | node v S f ih =>
    change S.card + k ≤ d ∧ ∀ u hu, fits d (f u hu) 1 at h
    let c := fun u => if hu : u ∈ S then treeValues z (f u hu) else (1,1)
    let p := fun u => (c u).1
    let q := fun u => (c u).2
    let a := ∏ u ∈ S, p u
    let b := z*a - ∑ u ∈ S, q u * ∏ i ∈ S.erase u, p i
    change b ≠ 0 ∧ a ≠ 0 ∧ (0 < k → r < ‖b / a‖)
    have hc (u : V) (hu : u ∈ S) : p u ≠ 0 ∧ r < ‖p u / q u‖ := by
      obtain ⟨h₁,_,h₂⟩ := ih u hu 1 (h.2 u hu)
      simpa only [p,q,c,dite_eq_left hu] using And.intro h₁ (h₂ one_pos)
    have ha : a ≠ 0 := prod_ne_zero_iff.mpr fun u hu => (hc u hu).1
    have he : b / a = z - ∑ u ∈ S, (p u / q u)⁻¹ := by
      unfold b
      rw [sub_div,mul_div_cancel_right₀ z ha,div_eq_mul_inv,sum_mul]
      congr 1
      apply sum_congr rfl
      intro u hu
      have hp := (hc u hu).1
      have ht : (∏ i ∈ S.erase u, p i) * p u = a := prod_erase_mul _ _ hu
      rw [inv_div,← div_eq_mul_inv,div_eq_div_iff ha hp]
      rw [mul_assoc,ht]
    have hn : ‖∑ u ∈ S, (p u / q u)⁻¹‖ * r ≤ (S.card : ℝ) := by
      refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hr.le).trans ?_
      rw [sum_mul]
      have hu : ∀ u ∈ S, ‖(p u / q u)⁻¹‖ * r ≤ 1 := by
        intro u hu
        have hh := (hc u hu).2
        rw [norm_inv,inv_mul_le_iff₀ (hr.trans hh),mul_one]
        exact hh.le
      simpa using sum_le_sum hu
    have hl : ‖z‖ * r ≤ ‖b / a‖ * r + (S.card : ℝ) := by
      rw [he]
      have hm := mul_le_mul_of_nonneg_right (norm_sub_norm_le z (∑ u ∈ S, (p u / q u)⁻¹)) hr.le
      rw [sub_mul] at hm
      exact (sub_le_iff_le_add.mp hm).trans (by gcongr)
    refine ⟨?_,ha,?_⟩
    · intro hb
      simp [hb] at hl
      exact h₀.not_ge (hl.trans (by exact_mod_cast (Nat.le_of_add_right_le h.1)))
    · intro hk
      have hl' : (S.card : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show S.card ≤ d-1 by have := h.1; omega)
      by_contra! hh
      nlinarith [mul_le_mul_of_nonneg_right hh hr.le]

theorem tree_bound {d : ℕ} {z : ℂ} (T : WalkTree V) (h : fits d T 0)
    (hz : (treeValues z T).1 = 0) : ‖z‖ ≤ radius d := by
  by_contra! hh
  unfold radius at hh
  split at hh
  next hle =>
    have : d = 0 ∨ d = 1 := by omega
    rcases this with rfl|rfl
    · simp only [Nat.cast_zero] at hh
      refine (tree_exterior (r := ‖z‖ / 2) (z := z) (by positivity) ?_ ?_ T 0 h).1 hz
      · simp only [Nat.cast_zero]
        positivity
      · norm_num
        nlinarith [sq_pos_of_pos hh]
    · norm_num at hh
      exact (tree_exterior (r := 1) (z := z) (by norm_num) (by simpa using hh)
        (by simpa using hh) T 0 h).1 hz
  next hle =>
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
    have hr : 0 < Real.sqrt (d - 1 : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hs := Real.sq_sqrt (x := (d - 1 : ℝ)) (by linarith)
    have hm := mul_lt_mul_of_pos_right hh hr
    refine (tree_exterior (z := z) hr ?_ ?_ T 0 h).1 hz
    · nlinarith
    · rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      nlinarith

end InterlacingAndEntropy.Matching

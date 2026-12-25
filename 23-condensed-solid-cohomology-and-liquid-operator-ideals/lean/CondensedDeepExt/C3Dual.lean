import CondensedDeepExt.C3Sample
import CondensedDeepExt.C3Flag
noncomputable section
open Finset Module CondensedDeep CondensedDeep.Grass CondensedDeep.Descent
open scoped Classical
namespace CondensedDeepExt.C3Mean
variable {q : ℕ} [Fact q.Prime]


variable {X Y V J : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup V] [AddCommGroup J]
  [Module (ZMod q) X] [Module (ZMod q) Y] [Module (ZMod q) V] [Module (ZMod q) J]
  [Fintype X] [Fintype Y] [Fintype V] [Fintype J]


variable {l t j : ℕ}
lemma eval_kernel (hq : 11 ≤ q) (hV : finrank (ZMod q) V = 72)
    (hJ : finrank (ZMod q) J = j) (U : Spaces q V l) (f : ℕ → ℝ) :
    avg (fun x : Samples q V J => f (finrank (ZMod q) (entryMap (act x) U.val).ker)) =
    ∑ t ∈ range (l+1), f t * lawPair q j l t := by
  let g (x : Samples q V J) (t : ℕ) := f t *
    (if finrank (ZMod q) (entryMap (act x) U.val).range = l-t then 1 else 0)
  refine Eq.trans ?_ ((avg_sum (range (l+1)) g).trans ?_)
  · apply avg_congr
    intro x
    let L := entryMap (act x) U.val
    have ht := L.finrank_range_add_finrank_ker
    rw [U.property] at ht
    have hi : finrank (ZMod q) L.ker ∈ range (l+1) := mem_range.mpr (by omega)
    rw [sum_eq_single_of_mem _ hi]
    · change _ = f _ * (if finrank (ZMod q) L.range = l-finrank (ZMod q) L.ker then 1 else 0)
      rw [ite_eq_left (by omega),mul_one]
    intro b hb hne
    change f b * (if finrank (ZMod q) L.range = l-b then 1 else 0) = 0
    rw [mem_range] at hb
    rw [ite_eq_right (by omega),mul_zero]
  apply sum_congr rfl
  intro t _
  unfold g
  rw [avg_mul,product_rank hq hV hJ]

def evaluate (x _ : Samples q V J) : Module.End (ZMod q) V := act x

lemma layer_avg (hq : 11 ≤ q) (hV : finrank (ZMod q) V = 72)
    (hJ : finrank (ZMod q) J = j) (hl : l ≤ 36) (f : ℕ → ℝ) :
    avg (fun x : Samples q V J => mean (test evaluate) l f x x) =
      ∑ t ∈ range (l+1), f t * lawPair q j l t := by
  have hp : Nonempty (Spaces q V l) := Fintype.card_pos_iff.mp
    (by exact_mod_cast (spaces_pos (V := V) (q := q) (k := l) (by omega) hV (by omega)))
  refine (swap (fun (x : Samples q V J) (U : Spaces q V l) =>
    f (finrank (ZMod q) (entryMap (act x) U.val).ker))).trans ?_
  exact avg_eq (fun U => eval_kernel hq hV hJ U f)

variable {c d : ℕ → ℕ → ℝ}

theorem duality (hq : 11 ≤ q) (h : C3Flag.Transfers q 36 c d) (j : ℕ) :
    (∑ l ∈ range 37, ∑ t ∈ range (l+1), c l t * lawPair q j l t) = lawPair q j 36 36 := by
  let W := Fin 72 → ZMod q
  let B := Fin j → ZMod q
  have hw : finrank (ZMod q) W = 72 := by simp [W]
  have hb : finrank (ZMod q) B = j := by simp [B]
  let A := evaluate (q := q) (V := W) (J := B)
  have he := C3Flag.combine A (by omega) hw h
  rw [← mean_collision] at he
  let f (x : Samples q W B) (l : ℕ) := mean (test A) l (c l) x x
  refine Eq.trans ?_ ((avg_sum (range 37) f).symm.trans ?_)
  · apply sum_congr rfl
    intro l hl
    rw [mem_range] at hl
    exact (layer_avg hq hw hb (by omega : l ≤ 36) (c l)).symm
  refine (avg_congr (fun x => congrFun (congrFun he x) x)).trans ?_
  refine (layer_avg hq hw hb (le_refl 36) _).trans ?_
  simp

end CondensedDeepExt.C3Mean

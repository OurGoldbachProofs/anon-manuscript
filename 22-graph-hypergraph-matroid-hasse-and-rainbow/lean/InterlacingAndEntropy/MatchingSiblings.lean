module
public import InterlacingAndEntropy.MatchingSigning
public import InterlacingAndEntropy.EntropyMixedChoice
public import InterlacingAndEntropy.InterlacerCriterion
public import Mathlib.Data.Multiset.Sort

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Matching
open Complex Polynomial
open scoped Real



open Interlacing Finset

theorem ordered {d : ℕ} {p : ℂ[X]} (hp : p.Monic) (hd : p.natDegree = d) (hr : RealSplit p) :
    ∃ y : Fin d → ℝ, Monotone y ∧ p = liftList y := by
  let M := p.roots.map Complex.re
  let l := M.sort (· ≤ ·)
  have hl : l.length = d := by
    rw [show l = M.sort (· ≤ ·) from rfl, Multiset.length_sort]
    exact (Multiset.card_map _ _).trans ((IsAlgClosed.splits p).natDegree_eq_card_roots.symm.trans hd)
  let y := fun i : Fin d => l.get (i.cast hl.symm)
  refine ⟨y,?_,?_⟩
  · have h := List.pairwise_iff_get.mp (Multiset.pairwise_sort M (· ≤ ·))
    intro i j hij
    rcases hij.eq_or_lt with rfl|hij
    · exact le_rfl
    exact h _ _ ((Fin.cast_lt_cast hl.symm).mpr hij)
  have hy : univ.val.map y = M := by
    rw [Fin.univ_val_map,show List.ofFn y = l by
      exact (List.ofFn_congr hl l.get).symm.trans (List.ofFn_get l)]
    exact Multiset.sort_eq _ _
  have hre : (liftList y).roots = p.roots := by
    rw [lift_roots,show (fun j => (y j : ℂ)) = Complex.ofReal ∘ y from rfl,
      ← Multiset.map_map, hy]
    change Multiset.map _ (Multiset.map _ _) = _
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id' p.roots]
    apply Multiset.map_congr rfl
    intro z hz
    exact Complex.ext rfl ((hr.roots hp _ hz).symm)
  rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic hp,
    (IsAlgClosed.splits _).eq_prod_roots_of_monic (lift_monic y),hre]

variable {E Ω : Type} [Fintype E] [DecidableEq E] [Fintype Ω] [DecidableEq Ω]
  (P : (E → Ω) → ℂ[X]) {w : E → Ω → ℝ} {d : ℕ}

/-- Common interlacing of all siblings at any coordinate, allowing
deterministic assignments at an arbitrary subset of the others. -/
theorem siblings (hw : Law w) (hp : ∀ s, (P s).Monic)
    (hd : ∀ s, (P s).natDegree = d) (hu : StableFamily P) (hs : ConjugateFamily P)
    (e : E) :
    ∃ y : Ω → Fin d → ℝ, Weak y ∧
      ∀ i, Monotone (y i) ∧ mixture P (force w e i) = liftList (y i) := by
  have hi (i : Ω) := mixture_degree P _ (hw.force_one e i) hp hd
  choose y hm he using fun i => ordered (hi i).1 (hi i).2
    (mixture_split P _ (hw.force_one e i) hu hs)
  refine ⟨y,necessity y hm ?_,fun i => ⟨hm i,he i⟩⟩
  intro i j
  rw [← he i,← he j]
  have hc := force_compatible P (hw.force_one e j) hu e i
  simpa only [force,Function.update_idem] using hc

variable {V : Type} [Fintype V] [DecidableEq V]

theorem signing_siblings (G : SimpleGraph V) [DecidableRel G.Adj] {w : G.edgeSet → Bool → ℝ}
    (hw : Law w) (e : G.edgeSet) :
    ∃ y : Bool → Fin (Fintype.card V) → ℝ, Weak y ∧ ∀ i,
      Monotone (y i) ∧ mixture (characteristic G) (force w e i) = liftList (y i) :=
  siblings _ hw (fun _ => Matrix.charpoly_monic _) (fun _ => Matrix.charpoly_natDegree_eq_dim _)
    (signing_stable G) (signing_conjugate G) e

theorem sample_siblings (v : E → Ω → V → ℂ) (hw : Law w) (e : E) :
    ∃ y : Ω → Fin (Fintype.card V) → ℝ, Weak y ∧ ∀ i, Monotone (y i) ∧
      mixture (fun f => (Mixed.sample v f).charpoly) (force w e i) = liftList (y i) :=
  siblings _ hw (fun _ => Matrix.charpoly_monic _) (fun _ => Matrix.charpoly_natDegree_eq_dim _)
    (Mixed.sample_stable v) (Mixed.sample_real v) e

end InterlacingAndEntropy.Matching

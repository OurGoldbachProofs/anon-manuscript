module

public import InterlacingAndEntropy.SpectralHamming

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Spectral
open Matrix Module Finset WithLp

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

open InterlacingAndEntropy.Cube
variable {n q : ℕ}

omit [DecidableEq V] [DecidableEq W] in
theorem degree_transport (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : V → W) (he : Function.Injective e) (ha : ∀ x y, G.Adj x y → H.Adj (e x) (e y)) :
    G.maxDegree ≤ H.maxDegree := by
  apply G.maxDegree_le_of_forall_degree_le
  intro i
  refine le_trans ?_ (H.degree_le_maxDegree (e i))
  rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
  exact card_le_card_of_injOn e (fun x hx =>
    (H.mem_neighborFinset _ _).mpr (ha i x ((G.mem_neighborFinset i x).mp hx))) he.injOn

omit [DecidableEq W] in
/-- Some translate of a finite configuration sees at least the ambient density. -/
theorem translate_half [AddGroup V] (s : Finset V) (e : W → V)
    (h : Fintype.card V < 2 * #s) [Nonempty W] :
    ∃ a : V, Fintype.card W < 2 * #{x | a + e x ∈ s} := by
  have hsum (x : W) : ∑ a : V, (if a + e x ∈ s then 1 else 0) = #s := by
    have ht := Equiv.sum_comp (Equiv.addRight (e x)) (fun y => if y ∈ s then 1 else (0 : ℕ))
    rw [Fintype.sum_ite_mem] at ht
    exact ht.trans (by simp)
  by_contra! hn
  have hh := sum_le_sum (s := univ) (fun a _ => hn a)
  simp only [card_filter, ← mul_sum] at hh
  rw [sum_comm, sum_congr rfl fun x _ => hsum x] at hh
  simp only [sum_const, card_univ, smul_eq_mul] at hh
  have hlt := Nat.mul_lt_mul_of_pos_left h (Fintype.card_pos (α := W))
  linarith

/-- It suffices to transport the cube edges in every translate. -/
theorem cayley_cube [AddGroup V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < n) (e : Q n → V) (he : Function.Injective e)
    (ha : ∀ a x y, (cubeGraph n).Adj x y → G.Adj (a + e x) (a + e y))
    (s : Finset V) (h : Fintype.card V < 2 * #s) :
    Real.sqrt n ≤ (G.induce (s : Set V)).maxDegree := by
  obtain ⟨a, hsmall⟩ := translate_half s e h
  let t := univ.filter fun x => a + e x ∈ s
  have hcard : 2^(n-1) < #t := by
    have heq : Fintype.card (Q n) = 2 * 2^(n-1) := by
      rw [Q.card, mul_comm, ← pow_succ, Nat.sub_add_cancel hn]
    exact Nat.lt_of_mul_lt_mul_left (heq ▸ hsmall)
  let f : ↥t → ↥s := fun x => ⟨a + e x, (mem_filter.mp x.property).2⟩
  have hf : Function.Injective f := fun _ _ hxy =>
    Subtype.ext (he (add_left_cancel (congrArg Subtype.val hxy)))
  refine (huang_interlacing n hn t hcard).trans ?_
  exact_mod_cast degree_transport ((cubeGraph n).induce (t : Set (Q n)))
    (G.induce (s : Set V)) f hf (fun x y => ha a x y)

/-- Every cyclic alphabet contains a two-letter translated subcube. -/
theorem hamming_root (hn : 0 < n) (hq : 2 ≤ q) (s : Finset (Word n q))
    (h : q^n < 2 * #s) :
    Real.sqrt n ≤ ((hamming n q).induce (s : Set (Word n q))).maxDegree := by
  let : NeZero q := ⟨by omega⟩
  let c : Bool → Fin q := fun b => if b then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hc : Function.Injective c := by
    intro a b ha
    cases a <;> cases b <;> simp [c] at *
  let e : Q n → Word n q := fun x i => c (x i)
  have he : Function.Injective e := fun x y hxy => funext fun i => hc (congrFun hxy i)
  refine cayley_cube (hamming n q) hn e he ?_ s (by simpa [Word] using h)
  intro a x y hxy
  change ∃! i, x i ≠ y i at hxy
  change ∃! i, (a + e x) i ≠ (a + e y) i
  simpa only [Pi.add_apply, e, ne_eq, add_right_inj, hc.eq_iff] using hxy

end InterlacingAndEntropy.Spectral

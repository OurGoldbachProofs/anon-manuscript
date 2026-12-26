import TwistCompatibility.Elliptic.Boundary.Eq9Counting

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TwistCompatibility.Elliptic.SharpCounts
open Matrix Module Finset
open scoped Classical
open TwistCompatibility.Upstream.Frequency
open Boundary.EqNine
variable {K : Type} [Field K] {n : ℕ}

open Boundary
variable {m g l d r : ℕ} [CharP K 2]

omit [CharP K 2] in
theorem two_values {S : Type} [Fintype S] (z : S → K)
    (a b c : K) (ha : a ≠ 0) (he : ∀ s, z s * a + (b + z s ^ 2 * c) = 0) :
    Fintype.card (Set.range z) ≤ 2 := by
  cases isEmpty_or_nonempty S with
  | inl h => simp
  | inr h =>
    obtain ⟨s⟩ := h
    by_cases h0 : ∀ t, z t = z s
    · have e : Subsingleton (Set.range z) := by
        constructor
        rintro ⟨_,u,rfl⟩ ⟨_,v,rfl⟩
        exact Subtype.ext ((h0 u).trans (h0 v).symm)
      exact (Fintype.card_le_one_iff_subsingleton.mpr e).trans (by decide)
    push Not at h0
    obtain ⟨t,hne⟩ := h0
    have aux (u : S) (hu : z u ≠ z s) : a+(z u+z s)*c = 0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr hu)
      rw [mul_zero]
      linear_combination he u - he s
    have ht := aux t hne
    have hc : c ≠ 0 := fun e => ha (by simpa [e] using ht)
    let x : Set.range z := ⟨_,Set.mem_range_self s⟩
    let y : Set.range z := ⟨_,Set.mem_range_self t⟩
    rw [← card_univ]
    refine (card_le_card ?_).trans (card_le_two (a := x) (b := y))
    rintro ⟨_,u,rfl⟩ _
    by_cases hu : z u = z s
    · exact mem_insert.mpr (.inl (Subtype.ext hu))
    have eq := add_left_cancel (a := a) ((aux u hu).trans ht.symm)
    exact mem_insert.mpr (.inr (mem_singleton.mpr (Subtype.ext
      (add_right_cancel (mul_right_cancel₀ hc eq)))))

theorem cramer_two {S J : Type} [Fintype J] [Fintype S] [DecidableEq J]
    (B : Matrix J J K) (hb : B.det ≠ 0) (a b : J → K) (z : S → K)
    (he : ∀ s, z s * B.det ^ 2 + ∑ i, B i i * (B.cramer (a + z s • b) i)^2 = 0) :
    Fintype.card (Set.range z) ≤ 2 := by
  apply two_values z _ (∑ i, B i i * (B.cramer a i)^2)
      (∑ i, B i i * (B.cramer b i)^2) (pow_ne_zero 2 hb)
  intro s
  rw [← he s]
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    add_pow_char,mul_pow,mul_add,sum_add_distrib,mul_sum,mul_left_comm (z s ^ 2)]

variable (A : Family K n m g l) (I : Finset (Fin m)) (P : Finset (Fin n))

theorem coordinates {S : Type} [Fintype S] [Nonempty S] (f : S → Freq K n m)
    (hi : I.card = d) (hp : P.card = g+d+r)
    (hstr : ∀ s, A.stratum d r (f s)) (he : ∀ s, (A.block I P (f s)).det ≠ 0)
    (hw : ∀ s t, ∀ i : ↥I, (f s).2 i = (f t).2 i)
    (ht : ∀ s t, ∀ i : ↥P, (f s).1 i = (f t).1 i) (j : Pencil.Free P) :
    Fintype.card (Set.range fun s => (f s).1 j) ≤ 2 := by
  obtain ⟨s⟩ := ‹Nonempty S›
  let a : Family.Idx g I P → K :=
    Sum.elim (fun i => (f s).1 i * A.G i j + (A.Lᵀ * A.H) i j + (A.Lᵀ * A.H) j i)
      (Sum.elim (fun i => A.Y i j) fun i => (f s).2 i * A.B i j + A.U i j)
  let b : Family.Idx g I P → K :=
    Sum.elim (fun i => A.G j i) (Sum.elim 0 fun i => A.N i j)
  apply cramer_two _ (he s) a b
  intro t
  have ec : a + (f t).1 j • b = fun i => A.border (f t) (Family.embed I P i) (.inl j) := by
    rw [← A.column_eval I P (hw s t) (ht s t) j]
    funext i
    rcases i with i | (i|i) <;>
      simp [a,b,Family.column,Pencil.coord,mul_comm,add_comm]
  have ed : A.border (f t) (.inl j) (.inl j) = (f t).1 j :=
    Tangent.diagonal_entry A.G A.L A.H (f t).1 j
  have er : (A.border (f t)).rank = Fintype.card (Family.Idx g I P) := by
    rw [(hstr t).2.1]
    simp [Family.Idx,hi,hp]
    omega
  rw [ec,A.fixed_block I P (hw s t) (ht s t),← ed]
  exact Chart.cramerRelation (A.border (f t)) (Family.embed I P) (A.symmetric (f t))
    (he t) er (.inl j)

end TwistCompatibility.Elliptic.SharpCounts

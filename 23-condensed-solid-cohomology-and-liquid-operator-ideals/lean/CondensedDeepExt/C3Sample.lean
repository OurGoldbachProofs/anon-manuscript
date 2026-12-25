import CondensedDeepExt.C3Pairs
import CondensedDeepExt.C3RankLaw
import CondensedDeepExt.C3Flag
noncomputable section
open Finset Module CondensedDeep CondensedDeep.Grass CondensedDeep.Descent
open scoped Classical
namespace CondensedDeepExt.C3Mean
variable {q : ℕ} [Fact q.Prime]


variable {X Y V J : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup V] [AddCommGroup J]
  [Module (ZMod q) X] [Module (ZMod q) Y] [Module (ZMod q) V] [Module (ZMod q) J]
  [Fintype X] [Fintype Y] [Fintype V] [Fintype J]


open C3RankLaw
variable {m n l t j : ℕ}

lemma distribution (hq : 11 ≤ q) (hX : finrank (ZMod q) X = m)
    (hY : finrank (ZMod q) Y = n) (d : ℕ) :
    avg (fun L : X →ₗ[ZMod q] Y =>
      if finrank (ZMod q) (LinearMap.range L) = d then 1 else 0) = prob q m n d := by
  by_cases h : m < d ∨ n < d
  · rw [prob_zero hq h]
    apply avg_eq
    intro L
    apply ite_eq_right
    have h₁ := L.finrank_range_le
    have h₂ := (LinearMap.range L).finrank_le
    omega
  exact (avg_indicator (fun L : X →ₗ[ZMod q] Y => finrank (ZMod q) L.range) d).trans
    (law hq hX hY (by omega) (by omega))

lemma integral (hq : 11 ≤ q) (hX : finrank (ZMod q) X = m)
    (hY : finrank (ZMod q) Y = n) (f : ℕ → ℝ) :
    avg (fun L : X →ₗ[ZMod q] Y => f (finrank (ZMod q) L.range)) =
      ∑ d ∈ range (m+1), prob q m n d * f d := by
  let g (L : X →ₗ[ZMod q] Y) (d : ℕ) :=
    f d * (if finrank (ZMod q) L.range = d then 1 else 0)
  refine Eq.trans ?_ ((avg_sum (range (m+1)) g).trans ?_)
  · apply avg_congr
    intro L
    have h : finrank (ZMod q) L.range < m+1 := Nat.lt_succ_of_le (hX ▸ L.finrank_range_le)
    simp [g,h]
  apply sum_congr rfl
  intro d _
  unfold g
  rw [avg_mul,distribution hq hX hY,mul_comm]

def lawPair (q j l t : ℕ) := ∑ d ∈ range (l+1),
  prob q l j d * prob q d (72-l) (l-t)

abbrev Samples (q : ℕ) [Fact q.Prime] (V J : Type) [AddCommGroup V]
    [AddCommGroup J] [Module (ZMod q) V] [Module (ZMod q) J] :=
  (V →ₗ[ZMod q] J) × (J →ₗ[ZMod q] V)

def act (x : Samples q V J) : Module.End (ZMod q) V := x.2 ∘ₗ x.1

lemma product_rank (hq : 11 ≤ q) (hV : finrank (ZMod q) V = 72)
    (hJ : finrank (ZMod q) J = j) (U : Spaces q V l) (t : ℕ) :
    avg (fun x : Samples q V J =>
      if finrank (ZMod q) (entryMap (act x) U.val).range = l-t then 1 else 0) =
      lawPair q j l t := by
  let S := U.val
  have hs : finrank (ZMod q) S = l := U.property
  let _ := Fintype.ofFinite (V ⧸ S)
  have ht : finrank (ZMod q) (V ⧸ S) = 72-l := by
    have := S.finrank_quotient_add_finrank
    omega
  let f (d : ℕ) : ℝ := if d = l-t then 1 else 0
  let g (L : S →ₗ[ZMod q] J) (R : J →ₗ[ZMod q] V) :=
    f (finrank (ZMod q) (S.mkQ ∘ₗ (R ∘ₗ L)).range)
  refine (avg_prod (fun L R => g (L ∘ₗ S.subtype) R)).trans ?_
  rw [reduce_left S (fun L => avg (g L))]
  refine Eq.trans ?_ (integral hq hs hJ (fun d => prob q d (72-l) (l-t)))
  apply avg_congr
  intro L
  exact (reduce_right L S f).trans (distribution hq rfl ht _)

end CondensedDeepExt.C3Mean

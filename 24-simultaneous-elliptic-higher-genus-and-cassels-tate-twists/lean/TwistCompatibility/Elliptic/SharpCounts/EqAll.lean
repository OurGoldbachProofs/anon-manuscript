import TwistCompatibility.Elliptic.SharpCounts.EqBest
import TwistCompatibility.Elliptic.SharpCounts.EqChartSum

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
open TwistCompatibility.Upstream.Graph (Data)
variable {m g l a b k : ℕ} [CharP K 2] [Fintype K]
local notation "q" => Fintype.card K

theorem total (A : Family K n m g l)
    (a b : Freq K n m → Col K n → K) (hb : ∀ p x y, b p (x+y) = b p x + b p y)
    (R : Matrix (Fin l) (Fin n) K) (u v : Col K l) :
    (∑ p, |A.term p (a p) (b p) R u v|) ≤
      (4:ℤ)^(n+m+l) * q^(2*(n+m)-g) := by
  let S := {p // A.active p}
  let T := Finset (Fin m) × Finset (Fin n)
  have h (s : S) : ∃ w : T, Fits A w.1 w.2 s := by
    obtain ⟨I,P,he⟩ := assign A s.property
    exact ⟨(I,P),he⟩
  choose w hw using h
  let cost (p : Freq K n m) := |A.term p (a p) (b p) R u v|
  have he : (∑ p, cost p) = ∑ s : S, cost s := by
    rw [← Finset.sum_filter_of_ne (p := A.active) (s := univ) (f := cost) (by
      intro p _ h'
      by_contra hn
      exact h' (by unfold cost; rw [A.inactive hn,abs_zero]))]
    exact Finset.sum_subtype _ (by simp) _
  change (∑ p, cost p) ≤ _
  rw [he,← Fintype.sum_fiberwise w]
  have hbound (j : T) :
      (∑ s : {s // w s = j}, cost s.val.val) ≤
        2^n * 2^(m+l) * (q:ℤ)^(2*(n+m)-g) := by
    refine chart_sum A j.1 j.2 (fun s : {s // w s = j} => s.val.val)
      (Subtype.val_injective.comp Subtype.val_injective) a b hb R u v ?_
    rintro ⟨s,rfl⟩
    exact hw s
  refine (sum_le_sum (s := univ) fun j _ => hbound j).trans ?_
  simp only [T,sum_const,card_univ,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [← mul_assoc,← pow_add,← pow_add,← pow_add,show (4:ℤ) = 2^2 by decide,← pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by decide) (by omega)) (by positivity)

theorem system (A : System K n m g l) :
    Nat.card {z // A.good z} ≤ 4^(n+m+l) * q^(n+m-g) := by
  have pivot (w : Col K l) :
      (∑ p, A.contribution w p) ≤ (4:ℤ)^(n+m+l) * q^(2*(n+m)-g) := by
    refine le_trans ?_ (total (A.family w) (A.fx w) (A.fy w) (A.fy_add w) A.P A.px A.py)
    exact sum_le_sum fun p _ => (A.eliminate w p).le.trans (le_abs_self _)
  have h := sum_le_sum (s := univ) fun w _ => pivot w
  rw [← A.expansion,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul] at h
  have hle := A.Y.rank_le_card_width
  rw [A.independent.rank_matrix,Fintype.card_fin,Fintype.card_fin] at hle
  have hh : Nat.card {z // A.good z} * q^(n+m+l) ≤
      q^l * (4^(n+m+l) * q^(2*(n+m)-g)) := by exact_mod_cast h
  rw [mul_left_comm,← pow_add,show l+(2*(n+m)-g) = n+m-g + (n+m+l) by omega,
    pow_add _ (n+m-g),← mul_assoc] at hh
  exact le_of_mul_le_mul_right hh (by positivity)

theorem problem (P : Problem K a b n k) :
    Nat.card {z // P.solutions z} ≤ 4^(n+b) * q^(n+b-P.outputRank) := by
  rcases P.exact_expansion with h | ⟨m,g,A,hm,hr,⟨E⟩,_⟩
  · exact h.2.le.trans (Nat.zero_le _)
  rw [Nat.card_congr E,hr,show n+b-(g+P.W.rank) = n+m-g by omega,
    show n+b = n+m+P.W.rank by omega]
  exact system A

def prefactor (b : ℕ) := if b ≤ 4 then 2^(b-1) else 4^b

theorem improved (b : ℕ) : Chain.Uniform b (prefactor b) := by
  by_cases hb : b ≤ 4 ∧ b ≠ 0
  · obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.2
    rw [prefactor,ite_eq_left hb.1,Nat.succ_sub_one]
    exact short_locus (by omega)
  have hc : prefactor b = 4^b := by
    unfold prefactor
    split
    · obtain rfl : b = 0 := by omega
      rfl
    rfl
  rw [hc]
  intro L hL hc' hf k a P D f S hS hn he p
  obtain ⟨n,m,⟨O⟩⟩ := order_exists D S he
  have hs : n+m = S.card := by simpa using Fintype.card_congr O.e
  have h := problem (O.problem P f hn p)
  rw [hs,O.rank_eq] at h
  rw [← hS,Nat.card_congr (O.locusEquiv P f hn p)]
  exact h

theorem eq9 (P : Ports K a) (D : Data K k) (f : Fin k → K) (S : Finset (Fin k))
    (hn : Ports.Normal D) (he : ∀ i, D.e i = 0 ∨ D.e i = 1) (p : Col K a) :
    Nat.card {v // P.Locus D f S p v} ≤ prefactor S.card * q^(S.card - (tests D f S).rank) :=
  improved _ K P D f S rfl hn he p

end TwistCompatibility.Elliptic.SharpCounts

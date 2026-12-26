import TwistCompatibility.Elliptic.SharpCounts.EqAll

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

open TwistCompatibility.Upstream.Graph (Data)
variable {m : ℕ}

def RealBound (b : ℕ) (c : ℝ) : Prop :=
  ∀ (L : Type) [Field L] [CharP L 2] [Fintype L] {k a : ℕ}
    (P : Ports L a) (D : Data L k) (f : Fin k → L) (S : Finset (Fin k)),
    S.card = b → Ports.Normal D → (∀ i, D.e i = 0 ∨ D.e i = 1) →
    ∀ p : Col L a, (Nat.card {v // P.Locus D f S p v} : ℝ) ≤
      c * (Fintype.card L : ℝ)^(S.card - (tests D f S).rank)

theorem real_lower {C : ℝ} (h : RealBound (m+1) C) : (2:ℝ)^m ≤ C := by
  by_contra! hlt
  obtain ⟨n,hn⟩ := exists_nat_gt ((m:ℝ) * 2^m / (2^m-C))
  let L := GaloisField 2 (n+1)
  let : Fintype L := Fintype.ofFinite L
  let q := Fintype.card L
  have hq : n < q := by
    unfold q
    rw [← Nat.card_eq_fintype_card,GaloisField.card 2 (n+1) (by omega)]
    exact (Nat.lt_succ_self n).trans Nat.lt_two_pow_self
  have h₁ : (m:ℝ)*2^m < (q:ℝ)*(2^m-C) :=
    (div_lt_iff₀ (sub_pos.mpr hlt)).mp (hn.trans (by exact_mod_cast hq))
  have hb := h L (Chain.ports L) (Chain.data L m) 0 univ (by simp)
    (Chain.normal L m) (fun _ => Or.inr rfl) 0
  rw [Chain.exact_count,Chain.rank_one,card_univ,Fintype.card_fin,Nat.add_sub_cancel] at hb
  cases m with
  | zero => simp at hb; exact hlt.not_ge hb
  | succ j =>
    have hl := Chain.power_gap (2*q) j (by omega)
    have hr : (2*(q:ℝ))^(j+1) ≤ C*q^(j+1) + (↑(j+1:ℕ):ℝ)*(2*q)^j := by
      have e : (2*(q:ℝ))^(j+1) ≤ (↑((2*q-1)^(j+1)):ℝ) + (↑(j+1:ℕ):ℝ)*(2*q)^j := by
        exact_mod_cast hl
      exact e.trans (add_le_add_left hb _)
    have ht := mul_lt_mul_of_pos_right h₁ (by positivity : 0 < (q:ℝ)^j)
    rw [mul_pow,mul_pow,pow_succ (q:ℝ),pow_succ] at hr
    rw [pow_succ] at ht
    push_cast at hr ht
    nlinarith only [ht,hr,show 0 ≤ ((j:ℝ)+1) * 2^j * (q:ℝ)^j from by positivity]

theorem real_optimal (hm : m ≤ 3) (C : ℝ) :
    RealBound (m+1) C ↔ (2:ℝ)^m ≤ C := by
  refine ⟨real_lower,?_⟩
  intro hc L hL h₂ ht k a P D f S hS hn he p
  exact le_trans (by exact_mod_cast short_locus hm L P D f S hS hn he p)
    (mul_le_mul_of_nonneg_right hc (by positivity))

variable {k a : ℕ}
local notation "F" => ZMod 2

def countLabels (labels : Finset Label) (P : Label → Ports F a)
    (D : Data F k) (f : Fin k → F) (S : Finset (Fin k)) (p : Label → Col F a) :=
  ∑ i ∈ labels, Nat.card {v // (P i).Locus D f S (p i) v}

theorem binary_count (labels : Finset Label) (P : Label → Ports F a)
    (D : Data F k) (f : Fin k → F) (S : Finset (Fin k)) (p : Label → Col F a)
    (hn : Ports.Normal D) (he : ∀ i, D.e i = 0 ∨ D.e i = 1) :
    countLabels labels P D f S p ≤
      labels.card * (prefactor S.card * 2^(S.card-(tests D f S).rank)) := by
  refine (sum_le_sum (s := labels) fun i _ => eq9 (P i) D f S hn he (p i)).trans_eq ?_
  rw [sum_const,smul_eq_mul,ZMod.card]

/-- Hold the nonempty fiber fixed and impose the simultaneous labels. -/
theorem threshold (E G H : Normalized.Curve) (m : ℕ) :
    let N := fun T => countLabels T (fun _ => Chain.ports F) (Chain.data F m) 0 univ 0
    3^m ≤ N (E.labels ∩ G.labels ∩ H.labels) ∧
    N (Sharp.joint (Descent.examples.eraseIdx 0)) = 3^m ∧
    N (Sharp.joint Descent.examples) = 0 := by
  intro N
  have hc (T : Finset Label) : N T = T.card * 3^m := by
    simp only [N,countLabels,Pi.zero_apply,Chain.exact_count,ZMod.card,sum_const,smul_eq_mul]
  have h₃ : Sharp.joint (Descent.examples.eraseIdx 0) = {3} :=
    Option.some.inj (congrArg List.head? Sharp.exact_intersections.2.2)
  rw [hc,hc,hc,h₃,Sharp.exact_intersections.2.1,card_singleton,one_mul,card_empty,zero_mul]
  exact ⟨Nat.le_mul_of_pos_left _ (three_labels E G H),rfl,rfl⟩

end TwistCompatibility.Elliptic.SharpCounts

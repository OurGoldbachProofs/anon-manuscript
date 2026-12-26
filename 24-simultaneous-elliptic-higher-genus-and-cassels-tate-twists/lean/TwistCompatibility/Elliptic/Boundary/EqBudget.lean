import TwistCompatibility.Elliptic.Boundary.EqFrequency
import TwistCompatibility.Elliptic.Boundary.EqAffine

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary.EqNine
open Matrix Finset
open scoped Classical
open TwistCompatibility.Upstream.Frequency

/-- A uniform constant independent of the finite field and of the coefficients. -/
def constant (n m g l : ℕ) := (n+1) * ((n+1) * (frequencyCost n m g * 2^(m+l)))

namespace Family
variable {K : Type} [Field K] [Fintype K] [CharP K 2]
  {n m g l d r : ℕ} (A : Family K n m g l)

def term (p : Freq K n m) (f h : Col K n → K) (R : Matrix (Fin l) (Fin n) K)
    (s t : Col K l) : ℤ :=
  (Fintype.card K : ℤ)^(2*m) * gated (A.M p.1) (A.C p) (A.ax p) (A.ay p) f h
    (affineMask (fromRows A.B R) (Sum.elim A.bx s) (Sum.elim A.by' t) univ)

theorem inactive {p : Freq K n m} (hp : ¬ A.active p) (f h : Col K n → K)
    (R : Matrix (Fin l) (Fin n) K) (s t : Col K l) : A.term p f h R s t = 0 := by
  unfold term
  apply mul_eq_zero_of_right
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
  split
  · rename_i e
    unfold affineMask
    split
    · rename_i u
      exact (hp ⟨x,y,e.1,e.2,fun j => u (.inl j) (mem_univ _)⟩).elim
    · rw [zero_mul]
  · rfl

theorem rank_bounds {p : Freq K n m} (hp : A.stratum d r p) : g+d+r ≤ n := by
  have h := (ranks (A.M p.1) (A.C p)).2
  rw [← border,hp.1,hp.2.1,Fintype.card_fin] at h
  omega

/-- Absolute value of one frequency contribution, after summing the free lower variables. -/
theorem magnitude {p : Freq K n m} (hp : A.stratum d r p)
    (f h : Col K n → K) (hh : ∀ x y, h (x+y) = h x + h y)
    (R : Matrix (Fin l) (Fin n) K) (s t : Col K l) :
    |A.term p f h R s t| ≤ 2^(m+l) * (Fintype.card K : ℤ)^(2*m + 2*(n-g-d)-r) := by
  have hr := A.rank_bounds hp
  have hb := affine_bound (A.M p.1) (A.C p) (A.ax p) (A.ay p)
    (fromRows A.B R) (Sum.elim A.bx s) (Sum.elim A.by' t) univ f h hh
  rw [card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at hb
  have hv := border_value (A.M p.1) (A.C p)
  rw [← border,hp.2.1,Fintype.card_fin,
    show 2*(n+Fintype.card (Fin g ⊕ Fin m)) - (2*(g+d)+r) =
      2*Fintype.card (Fin g ⊕ Fin m) + (2*(n-g-d)-r) by omega,pow_add] at hv
  have hg := mul_left_cancel₀ (by positivity :
    (Fintype.card K : ℤ)^(2*Fintype.card (Fin g ⊕ Fin m)) ≠ 0) hv
  rw [hg] at hb
  rw [term,abs_mul,abs_of_nonneg (by positivity : (0 : ℤ) ≤ (Fintype.card K : ℤ)^(2*m)),
    show 2*m+2*(n-g-d)-r = 2*m+(2*(n-g-d)-r) by omega,pow_add _ (2*m),mul_left_comm]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

def price (d r : ℕ) (p : Freq K n m) : ℤ :=
  if A.stratum d r p then 2^(m+l) * (Fintype.card K : ℤ)^(2*m + 2*(n-g-d)-r) else 0

omit [CharP K 2] in
theorem price_nonneg (d r : ℕ) (p : Freq K n m) : 0 ≤ A.price d r p := by
  unfold price
  split <;> positivity

theorem price_covers (p : Freq K n m) (f h : Col K n → K)
    (hh : ∀ x y, h (x+y) = h x + h y)
    (R : Matrix (Fin l) (Fin n) K) (s t : Col K l) :
    |A.term p f h R s t| ≤ ∑ d : Fin (n+1), ∑ r : Fin (n+1), A.price d r p := by
  by_cases hp : A.active p
  · obtain ⟨I,hi,_⟩ := A.select p
    have hr := ranks (A.M p.1) (A.C p)
    rw [← border,hi,Fintype.card_fin] at hr
    let d : Fin (n+1) := ⟨I.card,by omega⟩
    let r : Fin (n+1) := ⟨(A.border p).rank - 2*(g+I.card),by omega⟩
    have ok : A.stratum d r p := ⟨hi,by dsimp [r,d]; omega,hp⟩
    refine le_trans (b := A.price d r p) ?_ (le_trans
      (single_le_sum (f := fun i : Fin (n+1) => A.price d i p)
        (fun i _ => A.price_nonneg d i p) (mem_univ r))
      (single_le_sum (f := fun i : Fin (n+1) => ∑ j : Fin (n+1), A.price i j p)
        (fun i _ => sum_nonneg fun j _ => A.price_nonneg i j p) (mem_univ d)))
    rw [price,ite_eq_left ok]
    exact A.magnitude ok f h hh R s t
  · rw [A.inactive hp,abs_zero]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => A.price_nonneg i j p

theorem price_sum (d r : ℕ) :
    (∑ p, A.price d r p) ≤
      (frequencyCost n m g : ℤ) * 2^(m+l) * Fintype.card K ^ (2*(n+m)-g) := by
  by_cases h : g+d+r ≤ n
  · have he : (g+2*d+r) + (2*m + 2*(n-g-d)-r) = 2*(n+m)-g := by omega
    have hc : (Fintype.card {p // A.stratum d r p} : ℤ) ≤
        (frequencyCost n m g : ℤ) * Fintype.card K ^ (g+2*d+r) := by
      exact_mod_cast A.stratum_count d r
    have hle := mul_le_mul_of_nonneg_right hc
      (by positivity : (0:ℤ) ≤ 2^(m+l) * (Fintype.card K : ℤ)^(2*m + 2*(n-g-d)-r))
    rw [Fintype.card_subtype,← sum_boole,sum_mul] at hle
    simp only [ite_mul,one_mul,zero_mul] at hle
    exact hle.trans (le_of_eq (by rw [← he,pow_add]; ring))
  · have hn (p : Freq K n m) : ¬ A.stratum d r p := fun hp => h (A.rank_bounds hp)
    simp only [price,hn,↓reduceIte,sum_const_zero]
    positivity

/-- The bound for the complete sum, with the pivot frequencies still fixed.
The loss from the affine masks does not depend on the field. -/
theorem total_bound (f h : Freq K n m → Col K n → K)
    (hh : ∀ p x y, h p (x+y) = h p x + h p y)
    (R : Matrix (Fin l) (Fin n) K) (s t : Col K l) :
    (∑ p, |A.term p (f p) (h p) R s t|) ≤
      (constant n m g l : ℤ) * Fintype.card K ^ (2*(n+m)-g) := by
  refine (sum_le_sum (s := univ) fun p _ =>
    A.price_covers p (f p) (h p) (hh p) R s t).trans ?_
  rw [sum_comm]
  have hb (d : Fin (n+1)) :
      (∑ p, ∑ r : Fin (n+1), A.price d r p) ≤
        ∑ _ : Fin (n+1), (frequencyCost n m g : ℤ) * 2^(m+l) *
          Fintype.card K ^ (2*(n+m)-g) := by
    rw [sum_comm]
    exact sum_le_sum fun r _ => A.price_sum d r
  refine (sum_le_sum (s := univ) fun d _ => hb d).trans ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,constant]
  push_cast
  exact le_of_eq (by ring)

end Family
end TwistCompatibility.Elliptic.Boundary.EqNine

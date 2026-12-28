import CernySynchronizingAndSpectralDescentSystems.CsaConvolution
import CernySynchronizingAndSpectralDescentSystems.CsaProducts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CernySynchronizingAndSpectralDescentSystems

variable {P : Type} [CommGroup P] [Fintype P]

def conv (f g : P → ℤ) (y : P) : ℤ := ∑ x, f x * g (x⁻¹*y)

theorem conv_comm (f g : P → ℤ) (y : P) : conv f g y = conv g f y := by
  let s : P → P := fun x => x⁻¹*y
  have hs (x : P) : s (s x) = x := by
    unfold s
    rw [mul_inv_rev,inv_inv,mul_comm y⁻¹, mul_assoc,inv_mul_cancel,mul_one]
  exact Fintype.sum_equiv (⟨s,s,hs,hs⟩ : Equiv P P) _ _ (fun x => by
    change f x * g (s x) = g (s x) * f (s (s x))
    rw [hs,mul_comm])

def minor (a b : Bool → P → ℤ) (y : P) : ℤ :=
  conv (a false) (b true) y - conv (a true) (b false) y

theorem eliminate_row (a b : Bool → P → ℤ) (i : Bool) (y : P) :
    minor a b y = ∑ x,
      ((b true x-b false x)*a i (x⁻¹*y) - (a true x-a false x)*b i (x⁻¹*y)) := by
  simp only [sub_mul, Finset.sum_sub_distrib]
  change minor a b y = conv (b true) (a i) y - conv (b false) (a i) y -
    (conv (a true) (b i) y - conv (a false) (b i) y)
  rw [conv_comm (b true),conv_comm (b false)]
  cases i <;> unfold minor <;> abel

theorem diagonal_vanish (a b : Bool → P → ℤ) (S : Finset (Bool × P))
    (ha : ∀ g, ∑ s ∈ S, a s.1 (g*s.2) = 0)
    (hb : ∀ g, ∑ s ∈ S, b s.1 (g*s.2) = 0) (g : P) :
    ∑ s ∈ S, minor a b (g*s.2) = 0 := by
  conv_lhs =>
    arg 2
    ext s
    rw [eliminate_row a b s.1]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro x _
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [← mul_assoc, ha, hb, mul_zero, sub_zero]

variable {p : ℕ} [Fact p.Prime]

theorem determinant_test (hp : IsPGroup p P) (a b : Bool → P → ℤ)
    (hdet : ∃ y, minor a b y ≠ 0) (S : Finset (Bool × P))
    (ha : ∀ g, ∑ s ∈ S, a s.1 (g*s.2) = 0)
    (hb : ∀ g, ∑ s ∈ S, b s.1 (g*s.2) = 0) : p ∣ S.card := by
  by_contra hn
  obtain ⟨y,hy⟩ := hdet
  exact hy (integral_rigidity hp Prod.snd S hn (minor a b) (diagonal_vanish a b S ha hb) y)

variable [DecidableEq P] {L : Type} (A : DFA (Bool × P) L)

def rowDefect (a : L) (i : Bool) (x : P) : ℤ :=
  ((pre A [a] {(i,x)}).card : ℤ) - 1

theorem count_shifts (a : L) (S : Finset (Bool × P)) (v : List L) (g : P)
    (hv : ∀ x, act A v x = (x.1,g⁻¹*x.2))
    (he : (pre A ([a] ++ v) S).card = S.card) :
    ∑ s ∈ S, rowDefect A a s.1 (g*s.2) = 0 := by
  have hcell (s : Bool × P) :
      pre A ([a] ++ v) {s} = pre A [a] {(s.1,g*s.2)} := by
    ext x
    simp only [mem_pre,act_append,hv,Finset.mem_singleton,Prod.ext_iff,inv_mul_eq_iff_eq_mul]
  unfold rowDefect
  simp only [Finset.sum_sub_distrib,← hcell, ← Nat.cast_sum, total_fibres,he,
    Finset.sum_const,nsmul_eq_mul,mul_one,sub_self]

end CernySynchronizingAndSpectralDescentSystems

import TwistCompatibility.Genus2.MumfordV6.Composition

noncomputable section
namespace TwistCompatibility.Genus2.MumfordV6

open Polynomial PadicGeneral.Mumford Relation
open scoped Classical

variable {K A : Type*} [Field K] [AddCommGroup A] {f u v : K[X]}
variable {r : Fin 5 → K} {d : K}

/-- A single Cantor reduction. The second ordinate is the negated remainder
from the first pair. The final remainder is taken when the path terminates. -/
def Step (f : K[X]) (p q : K[X] × K[X]) : Prop :=
  p.1.Monic ∧ 2 < p.1.natDegree ∧ q.1.Monic ∧ q.1.natDegree < p.1.natDegree ∧
  q.2 = -(p.2 %ₘ p.1) ∧
    ∃ c : K, c ≠ 0 ∧ (p.2 %ₘ p.1)^2 - f = C c * (p.1*q.1)

def Reduces (u v : K[X]) (D : Pair f) : Prop :=
  ∃ z, ReflTransGen (Step f) (u,v) (D.u,z) ∧ D.v = z %ₘ D.u

/-- Each step lowers degree, including the case of a cubic interpolant. -/
theorem reduce_exists (hf : f.natDegree = 5) (hu : u.Monic) (hv : u ∣ v^2-f) :
    ∃ D : Pair f, Reduces u v D := by
  induction u using (measure (fun g : K[X] => g.natDegree)).wf.induction generalizing v with
  | h u ih =>
    have hl := degree_modByMonic_lt v hu
    have he := replace_ordinate hv (dvd_modByMonic_sub v u)
    by_cases ht : u.natDegree ≤ 2
    · exact ⟨⟨u,v %ₘ u,hu,ht,hl,he⟩,v,.refl,rfl⟩
    obtain ⟨w,c,hw,hc,hn,hk⟩ := residual_factor hu hf (lt_of_not_ge ht) hl he
    have hm : w ∣ (-(v %ₘ u))^2 - f := by
      rw [neg_sq,hk]
      exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    obtain ⟨D,z,hz,hD⟩ := ih w hn hw hm
    have hs : Step f (u,v) (w,-(v %ₘ u)) :=
      ⟨hu,lt_of_not_ge ht,hw,hn,rfl,c,hc,hk⟩
    exact ⟨D,z,.head hs hz,hD⟩

/-- Every legal chain of reductions preserves the descent value. -/
theorem Character.reduction (B : Character K A) (hr : Function.Injective r) (hd : d ≠ 0)
    {D : Pair (polynomial r d)} (h : Reduces u v D) :
    B.descent r d u = B.descent r d D.u := by
  obtain ⟨z,hz,_⟩ := h
  have hpath {x y : K[X] × K[X]} (hxy : ReflTransGen (Step (polynomial r d)) x y) :
      B.descent r d x.1 = B.descent r d y.1 := by
    induction hxy with
    | refl => rfl
    | tail _ hstep ih =>
      obtain ⟨hm,_,hn,_,_,c,hc,he⟩ := hstep
      exact ih.trans (B.residual hr hd hc hm hn he)
  exact hpath hz

/-- This specifies the actual sum, with the gcd cancellation, Bézout
interpolation and negation of residual ordinates included. -/
def Sum (P Q R : Pair f) : Prop :=
  ∃ U V, Compose f P.u P.v Q.u Q.v U V ∧ Reduces U V R

theorem sum_exists (hf : f.natDegree = 5) (P Q : Pair f) : ∃ R, Sum P Q R := by
  obtain ⟨U,V,h⟩ := compose_exists P.monic P.on_curve Q.u Q.v
  obtain ⟨hm,hv,_⟩ := compose_valid P.monic Q.monic P.on_curve Q.on_curve h
  obtain ⟨R,hr⟩ := reduce_exists hf hm hv
  exact ⟨R,U,V,h,hr⟩

def compose_reduce (hf : f.natDegree = 5) (P Q : Pair f) : Pair f :=
  Classical.choose (sum_exists hf P Q)

theorem compose_reduce_spec (hf : f.natDegree = 5) (P Q : Pair f) :
    Sum P Q (compose_reduce hf P Q) := Classical.choose_spec (sum_exists hf P Q)

theorem Character.additive (B : Character K A) (hr : Function.Injective r) (hd : d ≠ 0)
    {P Q R : Pair (polynomial r d)} (h : Sum P Q R) :
    B.descent r d R.u = B.descent r d P.u + B.descent r d Q.u := by
  obtain ⟨U,V,hc,hrd⟩ := h
  rw [← B.reduction hr hd hrd]
  exact B.composition hr hd P.monic Q.monic P.on_curve Q.on_curve hc

/-- Descent into the full square-class quotient over the base field. -/
def delta (r : Fin 5 → K) (d : K) (D : Pair (polynomial r d)) :
    Fin 5 → SquareClasses K := (universal K).descent r d D.u

theorem delta_add (hr : Function.Injective r) (hd : d ≠ 0)
    {P Q R : Pair (polynomial r d)} (h : Sum P Q R) :
    delta r d R = delta r d P + delta r d Q :=
  (universal K).additive hr hd h

theorem delta_compose_reduce (hr : Function.Injective r) (hd : d ≠ 0)
    (P Q : Pair (polynomial r d)) :
    delta r d (compose_reduce (quintic_degree r hd) P Q) = delta r d P + delta r d Q :=
  delta_add hr hd (compose_reduce_spec _ P Q)

theorem delta_double (hr : Function.Injective r) (hd : d ≠ 0)
    (P : Pair (polynomial r d)) :
    delta r d (compose_reduce (quintic_degree r hd) P P) = 0 := by
  rw [delta_compose_reduce hr hd]
  exact funext fun _ => (universal K).twice _

open Elliptic.Odd

def padic (p : ℕ) [Fact p.Prime] : Character ℚ_[p] Elliptic.Odd.Class :=
  ⟨cl,cl_mul,twice⟩

/-- The odd-prime coordinate map for all reduced pairs, including those
with irreducible abscissa and repeated points. -/
theorem padic_add {p : ℕ} [Fact p.Prime] {s : Fin 5 → ℚ_[p]} {e : ℚ_[p]}
    (hs : Function.Injective s) (he : e ≠ 0) {P Q R : Pair (polynomial s e)}
    (h : Sum P Q R) :
    descent s e R.u = descent s e P.u + descent s e Q.u :=
  (padic p).additive hs he h

end TwistCompatibility.Genus2.MumfordV6

import GeneralSkolemPositivity.Arithmetic
import GeneralSkolemPositivity.Algebra

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GeneralSkolemPositivity

/-- Numerical interface to one projective truncated Vojta call, after
fixing the variety, marked model, degree bound and height presentations.
outside includes the degree condition and avoidance of the returned locus. -/
structure TruncatedInput (X : Type*) where
  outside : X → Prop
  logCanonical : X → ℝ
  aux : X → ℝ
  disc : X → ℝ
  contact : X → ℝ
  ε : ℝ
  C : ℝ
  positive : 0 < ε
  estimate : ∀ x, outside x →
    logCanonical x ≤ disc x + contact x + ε * aux x + C

variable {X : Type*}

theorem uniform_branch (D : TruncatedInput X) {x : X} (hx : D.outside x)
    (same : D.aux x = D.logCanonical x) (half : D.ε = 1/2)
    {a Y d R : ℝ} (ha : 0 ≤ a) (cmp : Y ≤ a * D.logCanonical x)
    (different : D.disc x + D.contact x ≤ d + R) :
    Y ≤ 2*a * (d + R + D.C) := by
  have v := D.estimate x hx
  rw [same, half] at v
  exact branch_bound ha cmp (by linarith only [v, different])

/-- Finite contacts already paid for by the auxiliary generating list.
Additional base contacts may be present for a varying polynomial argument. -/
theorem paid_contacts (D : TruncatedInput X) {x : X} (hx : D.outside x)
    {δ e paid extra : ℝ} (he : 0 < e)
    (localPart : δ / e + paid ≤ D.logCanonical x)
    (support : D.contact x ≤ paid + extra) :
    δ ≤ e * (D.disc x + extra + D.ε * D.aux x + D.C) := by
  rw [mul_comm, ← div_le_iff₀ he]
  linarith only [localPart, support, D.estimate x hx]

theorem marked_lower {f c q δ b η n : ℝ} (hc : 0 < c)
    (localBound : Real.exp (-(q*δ)) ≤ c * |f|)
    (budget : q * δ ≤ b + η * n) :
    Real.exp (-b) / c * Real.exp (-η * n) ≤ |f| := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hc, mul_comm |f|, ← Real.exp_add]
  exact le_trans (Real.exp_le_exp.mpr (by linarith only [budget])) localBound

/-- A character of positive height in a quotient torus stops a lifted
orbit as soon as the discriminant and the boundary cost only logarithms. -/
theorem lifted_stop (D : TruncatedInput X) {x : X} (hx : D.outside x)
    (same : D.aux x = D.logCanonical x) (half : D.ε = 1/2)
    {δ p q : ℚ} (hd : 0 < δ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    {a Y loss : ℝ} (ha : 0 ≤ a) (cmp : Y ≤ a * D.logCanonical x)
    {n : ℕ} (lower : (δ : ℝ) * n ≤ Y + loss)
    (support : 2*a * (D.disc x + D.contact x + D.C) + loss ≤
      p * Real.log (n + 2) + q) :
    n < nodeLimit δ p q := by
  have h := uniform_branch D hx same half ha cmp
    (le_refl (D.disc x + D.contact x))
  exact stop_node hd hp hq (lower.trans ((add_le_add_left h loss).trans support))

#print axioms uniform_branch
#print axioms paid_contacts
#print axioms marked_lower
#print axioms lifted_stop

end GeneralSkolemPositivity

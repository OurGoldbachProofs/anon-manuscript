import TwistCompatibility.Elliptic.GlobalPlaces.BoundaryPlace

noncomputable section
namespace TwistCompatibility.Elliptic.GlobalPlaces.Sources
open Descent
open Restoration (X sol out)

/-- Exponents on the old primes, two and the sign. At every completion
the corresponding pair must come from an actual point on the twist. -/
def candidates (E : Normalized.Curve) (l : Label) (q : ℕ) : Set (X E.places.card) :=
  {v | Everywhere (twist E (Redei.signed l q)*E.H)
    (twist E (Redei.signed l q)*E.K) (vector E v)}

def equations (E : Normalized.Curve) (l : Label) (q : ℕ) : Submodule F (X E.places.card) :=
  sol E.core E.f (E.model.rules (E.encode (symbols E (Redei.signed l q)))) ⊓
    (E.model.L (Boundary.offset E.shift l)).comap (out E.core E.f)

theorem size (E : Normalized.Curve) (l : Label) (q : ℕ) :
    (equations E l q : Set (X E.places.card)).ncard = 2 ^ E.atPrime l q := by
  rw [← Nat.card_coe_set_eq]
  exact (Module.natCard_eq_pow_finrank (K := F) (V := ↥(equations E l q))).trans
    (by rw [Nat.card_zmod];rfl)

theorem signed_abs (l : Label) (q : ℕ) : (Redei.signed l q).natAbs = q := by
  unfold Redei.signed
  split <;> simp

theorem units (E : Normalized.Curve) (l : Label) {q : ℕ} (hq : q.Prime) (hn : q ∉ E.places) :
    ∀ p ∈ E.places, ((Redei.signed l q) : ZMod p) ≠ 0 := by
  intro p hp
  let : Fact p.Prime := ⟨(E.prime p hp).1⟩
  exact unit_prime hq (signed_abs l q) (fun e => hn (e ▸ hp))

theorem containment (E : Normalized.Curve) {l : Label} {q : ℕ}
    (hq : q.Prime) (hn : q ∉ E.places) (hr : q % 8 = Redei.qResidue l) :
    candidates E l q ⊆ (equations E l q : Set (X E.places.card)) := by
  intro v hv
  exact ⟨installed E (signed_ne hq l) (units E l hq hn) hv,boundary E hq hr hv⟩

theorem upper (E : Normalized.Curve) {l : Label} {q : ℕ}
    (hq : q.Prime) (hn : q ∉ E.places) (hr : q % 8 = Redei.qResidue l) :
    (candidates E l q).ncard ≤ 2 ^ E.atPrime l q :=
  (Set.ncard_le_ncard (containment E hq hn hr)).trans_eq (size E l q)

theorem small (E : Normalized.Curve) {l : Label} {q : ℕ}
    (hq : q.Prime) (hn : q ∉ E.places) (hr : q % 8 = Redei.qResidue l)
    (hs : E.atPrime l q ≤ 1) : (candidates E l q).ncard ≤ 2 := by
  apply (upper E hq hn hr).trans
  simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) hs

/-- Arbitrarily large signed primes work simultaneously for three
pairwise-disjoint normalized supports. -/
theorem three_actual (E G H : Normalized.Curve) (h₁ : Disjoint E.places G.places)
    (h₂ : Disjoint E.places H.places) (h₃ : Disjoint G.places H.places) :
    ∃ l, ∀ N : ℕ, ∃ q > N, q.Prime ∧ q ≠ 2 ∧ q ∉ E.places ∪ G.places ∪ H.places ∧
      q % 8 = Redei.qResidue l ∧ (candidates E l q).ncard ≤ 2 ∧
      (candidates G l q).ncard ≤ 2 ∧ (candidates H l q).ncard ≤ 2 := by
  obtain ⟨l,hl⟩ := E.simultaneous G H h₁ h₂ h₃
  refine ⟨l,fun N => ?_⟩
  obtain ⟨q,hq,hp,ho,hn,hr,he,hg,hh⟩ := hl N
  refine ⟨q,hq,hp,ho,hn,hr,?_⟩
  simp only [Finset.mem_union,not_or] at hn
  exact ⟨small E hp hn.1.1 hr he,small G hp hn.1.2 hr hg,small H hp hn.2 hr hh⟩

end TwistCompatibility.Elliptic.GlobalPlaces.Sources

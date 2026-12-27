import BergeFulkersonAndCubicMatchingSystems.BfmMazAlign
import BergeFulkersonAndCubicMatchingSystems.BfmCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm

namespace Maz

variable {V E : Type}

theorem starCount [Fintype E] [DecidableEq E] (s : Star E) (n : Nat) :
    (∑ e : E, ((if e = s.1 then n else 0) + (if e = s.2.1 then n else 0) +
      (if e = s.2.2 then n else 0))) = 3 * n := by
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  omega

theorem atBoth [DecidableEq V] [DecidableEq E] (G : Graph V E) (v : V) (e : E) (n : Nat) :
    (if e = (G.star v).1 then n else 0) + (if e = (G.star v).2.1 then n else 0) +
    (if e = (G.star v).2.2 then n else 0) =
    (if G.left e = v then n else 0) + (if G.right e = v then n else 0) := by
  obtain ⟨h₁,h₂,h₃⟩ := G.distinctAt v
  have h₄ := G.proper e
  have h₅ := G.incident v e
  unfold occurs at h₅
  split_ifs <;> grind

variable [Fintype V] [Fintype E]

def cutSize (G : Graph V E) (f : V → Bool) :=
  (Finset.univ.filter (fun e => f (G.left e) ≠ f (G.right e))).card

def volume (f : V → Bool) := (Finset.univ.filter (fun v => f v = true)).card

theorem degreeSum (G : Graph V E) (f : V → Bool) :
    3 * volume f = ∑ e : E, ((f (G.left e)).toNat + (f (G.right e)).toNat) := by
  classical
  have hv : volume f = ∑ v, (f v).toNat := by
    have bit (a : Bool) : a.toNat = if a = true then 1 else 0 := by cases a <;> rfl
    simp only [volume, bit, Finset.sum_boole, Nat.cast_id]
  rw [hv, Finset.mul_sum]
  calc
    _ = ∑ v : V, ∑ e : E, ((if G.left e = v then (f v).toNat else 0) +
        (if G.right e = v then (f v).toNat else 0)) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [← starCount (G.star v) (f v).toNat]
      exact Finset.sum_congr rfl (fun e _ => atBoth G v e _)
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem cutEquation (G : Graph V E) (f : V → Bool) :
    3 * volume f = cutSize G f + 2 * ∑ e, (f (G.left e) && f (G.right e)).toNat := by
  have h (a b : Bool) :
      a.toNat + b.toNat = (if a ≠ b then 1 else 0) + 2 * (a && b).toNat := by
    cases a <;> cases b <;> rfl
  rw [degreeSum G]
  simp only [h, Finset.sum_add_distrib, Finset.sum_boole, ← Finset.mul_sum, cutSize, Nat.cast_id]

theorem oddBoundary (G : Graph V E) (hb : Bridgeless G) (f : V → Bool)
    (h : volume f % 2 = 1) : 3 ≤ cutSize G f := by
  have hn : cutSize G f ≠ 1 := by
    intro hh
    obtain ⟨k,hk⟩ := Finset.card_eq_one.mp hh
    have he (e : E) : f (G.left e) ≠ f (G.right e) ↔ e = k := by
      simpa using (Finset.ext_iff.mp hk e)
    exact ((he k).mpr rfl) (hb k f (fun e ne => by by_contra hne; exact ne ((he e).mp hne)))
  have eq := cutEquation G f
  omega

/-- Integer numerator with fixed positive denominator q. -/
def Fractional (G : Graph V E) (q : Nat) (x : E → Nat) : Prop :=
  0 < q ∧ (∀ v, degree x (G.star v) = q) ∧
    ∀ f : V → Bool, volume f % 2 = 1 →
      q ≤ ∑ e with f (G.left e) ≠ f (G.right e), x e

theorem uniformThird (G : Graph V E) (hb : Bridgeless G) : Fractional G 3 (fun _ => 1) := by
  refine ⟨by decide, fun _ => rfl, fun f h => ?_⟩
  simpa only [Finset.sum_const, smul_eq_mul, mul_one, cutSize] using oddBoundary G hb f h

end Maz

end Bfm

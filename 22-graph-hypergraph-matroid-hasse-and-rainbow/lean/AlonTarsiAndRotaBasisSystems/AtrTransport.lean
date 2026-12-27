import AlonTarsiAndRotaBasisSystems.AtrTotal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Atr.Exchange

section
variable {n : ℕ} [NeZero n]

/-- Read the low nibble first, then row by row. -/
def atSlot (n : ℕ) [NeZero n] (w k : ℕ) : Fin n :=
  Fin.ofNat n ((w >>> (4 * k)) % 16)

def grid (n : ℕ) [NeZero n] (w : ℕ) (i j : Fin n) : Fin n :=
  atSlot n w (i.val * n + j.val)

noncomputable def value (n : ℕ) [NeZero n] (w : ℕ) := total (grid n w)

def readMap (n : ℕ) [NeZero n] (w k : ℕ) (i : Fin n) : Fin n :=
  atSlot n w (k * n * 2 + i.val)

def Valid (n : ℕ) [NeZero n] (w k : ℕ) :=
  ∀ i : Fin n, atSlot n w (k * n * 2 + n + (readMap n w k i).val) = i

instance (w k : ℕ) : Decidable (Valid n w k) := by unfold Valid; infer_instance

noncomputable def asPerm {w k : ℕ} (h : Valid n w k) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (readMap n w k)
    (Finite.injective_iff_bijective.mp (Function.LeftInverse.injective
      (g := fun i : Fin n => atSlot n w (k * n * 2 + n + i.val)) h))

def Transport (n : ℕ) [NeZero n] (L : Fin n → Fin n → Fin n) (b w : ℕ) :=
  Valid n w 0 ∧ Valid n w 1 ∧ ∀ i : Fin n, Valid n w (i.val + 2) ∧
    ∀ j, grid n b (readMap n w 0 i) (readMap n w (i.val + 2) j) = readMap n w 1 (L i j)

instance (L : Fin n → Fin n → Fin n) (b w : ℕ) : Decidable (Transport n L b w) := by
  unfold Transport
  infer_instance

theorem edge {L : Fin n → Fin n → Fin n} (he : Even (Fintype.card (Fin n)))
    {b : ℕ} {v : ℤ} (e : value n b = v) (w : ℕ) (h : Transport n L b w) : total L = v :=
  (relabel he L (grid n b) (asPerm h.1) (asPerm h.2.1)
    (fun i => asPerm (h.2.2 i).1) (fun i => (h.2.2 i).2)).trans e

theorem terminal {a : ℕ} (h : ∀ i j, grid n a i j = i) :
    value n a = (n.factorial : ℤ) ^ n := by
  rw [value, show grid n a = (fun i _ => i) from funext fun i => funext (h i),
    monoTotal, Fintype.card_fin]

theorem initial {a : ℕ} (h : ∀ i j, grid n a i j = j) :
    symbolSum (Fin n) = value n a := by
  rw [value, show grid n a = (fun _ j => j) from funext fun i => funext (h i),
    colorTotal]

end

variable {n : ℕ}

/-- To verify a guessed node value, substitute it at every self-loop. -/
def Check (L : Fin n → Fin n → Fin n) (i k x t : Fin n) (z v : ℤ) :=
  (L i t = L k x ∧ v = z) ∨ total (trade L i k x t) = v

theorem loop {L : Fin n → Fin n → Fin n} {i k x t : Fin n} {z : ℤ}
    (h : L i t = L k x) : Check L i k x t z z := Or.inl ⟨h,rfl⟩

theorem close {L : Fin n → Fin n → Fin n} {i k x : Fin n} (hik : i ≠ k)
    (z : ℤ) (v : Fin n → ℤ) (hc : ∀ t, Check L i k x t z (v t)) (hv : ∑ t, v t = -z) :
    total L = z := by
  have hs := garnir i k x L hik
  have hw (t : Fin n) : total (trade L i k x t) = v t ∨
      total (trade L i k x t) = total L ∧ v t = z := by
    rcases hc t with ⟨h, hz⟩ | h
    · exact Or.inr ⟨congrArg total (identical L i k x t h), hz⟩
    exact Or.inl h
  rcases lt_trichotomy (total L) z with h | h | h
  · have hle : ∑ t, total (trade L i k x t) ≤ ∑ t, v t :=
      Finset.sum_le_sum fun t _ => by rcases hw t with he|⟨he,ht⟩ <;> omega
    omega
  · exact h
  have hle : (∑ t, v t) ≤ ∑ t, total (trade L i k x t) :=
    Finset.sum_le_sum fun t _ => by rcases hw t with he|⟨he,ht⟩ <;> omega
  omega

theorem follow [NeZero n] {a b : ℕ} {i k x t : Fin n} {z v : ℤ}
    (he : Even (Fintype.card (Fin n))) (e : value n b = v)
    (w : ℕ) (h : Transport n (trade (grid n a) i k x t) b w) :
    Check (grid n a) i k x t z v :=
  Or.inr (edge he e w h)

end Atr.Exchange

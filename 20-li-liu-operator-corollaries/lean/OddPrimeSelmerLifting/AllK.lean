import OddPrimeSelmerLifting.Laurent
import OddPrimeSelmerLifting.PrimeTwist

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddPrimeSelmerLifting

open Matrix Finset

namespace OldPlaces
variable {I J : Type} [Fintype I] [Fintype J] {k : ℕ}
local notation "K" => ZMod 3
local notation "L" => LaurentSeries (ZMod 3)

/-- One linear condition at each varying old split place. -/
def conditions (A : Matrix I J K) (u : Fin k → I → K) (v : Fin k → J → K)
    (t : Fin k → K) := (pencil A u v t).rank

def generic (A : Matrix I J K) (u : Fin k → I → K) (v : Fin k → J → K)
    (z : Fin k → L) := (pencil (A.map (algebraMap K L))
      (fun i => algebraMap _ _ ∘ u i) (fun i => algebraMap _ _ ∘ v i) z).rank

variable {A : Matrix I J K} {u : Fin k → I → K} {v : Fin k → J → K}
  {a b : (Fin k → K) → ℕ} {m n r : ℕ}

/-- The second dimension uses the fixed global Euler characteristic.
No identification of the global dual with a matrix cokernel is assumed. -/
def Dimensions (A : Matrix I J K) (u : Fin k → I → K) (v : Fin k → J → K)
    (a b : (Fin k → K) → ℕ) (m n : ℕ) :=
  ∀ t, a t + conditions A u v t = m ∧ b t + conditions A u v t = n

theorem old_count (dims : Dimensions A u v a b m n) {z : Fin k → L}
    (h : excess (m - generic A u v z) (n - generic A u v z) ≤ r) :
    2^k ≤ #{t : Fin k → K | excess (a t) (b t) ≤ r} := by
  have g := laurent_count A u v z le_rfl
  simp only [opposite_rank, and_self] at g
  refine g.trans (card_le_card ?_)
  intro t ht
  have e : generic A u v z ≤ conditions A u v t := (mem_filter.mp ht).2
  obtain ⟨ha,hb⟩ := dims t
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  unfold excess at h ⊢
  omega

theorem old_iff (dims : Dimensions A u v a b m n) :
    (∃ z, excess (m - generic A u v z) (n - generic A u v z) ≤ r) ↔
      ∃ t, excess (a t) (b t) ≤ r := by
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨t,ht⟩ := card_pos.mp ((by positivity : 0 < 2^k).trans_le (old_count dims hz))
    exact ⟨t, (mem_filter.mp ht).2⟩
  · rintro ⟨t,ht⟩
    refine ⟨algebraMap K L ∘ t, ?_⟩
    have e : generic A u v (algebraMap K L ∘ t) = conditions A u v t := by
      rw [generic, ← map_pencil, extension_rank, conditions]
    obtain ⟨ha,hb⟩ := dims t
    rwa [e, ← ha, ← hb, Nat.add_sub_cancel, Nat.add_sub_cancel]

theorem necessary {c d : ℕ} (dims : Dimensions A u v a b m n)
    (data : ∃ t, ∃ i ≤ 1, ∃ j ≤ 1, ∃ x y, Change i j x y (a t) (b t) c d)
    (goal : c+d = r) :
    ∃ z, excess (m - generic A u v z) (n - generic A u v z) ≤ r := by
  obtain ⟨t,i,hi,j,hj,x,y,h⟩ := data
  obtain ⟨hc, hd⟩ := obligatory h hi hj
  exact (old_iff dims).mpr ⟨t, by unfold excess; omega⟩

/-- Choose old local cube coordinates, then a conjugacy class.
The group and the zeta function may use different realizations for each t. -/
theorem all_k {G : (Fin k → K) → Type} {B : Type} [∀ t, Group (G t)] [CommGroup B]
    {π : ∀ t, G t →* B} {F : ∀ t, ℕ → G t}
    {ζ : (Fin k → K) → ℂ → ℂ} {good : ℕ → Prop} {c d : ℕ → ℕ}
    {full rank sha phiSha : ℕ → ℕ} {sign : ℕ → ℤ} {N X H : ℝ}
    (dims : Dimensions A u v a b m n)
    (genericOK : ∃ z, excess (m - generic A u v z) (n - generic A u v z) ≤ r)
    (charts : ∀ t, ∀ i ≤ 1, ∀ j ≤ 1, Chart (π t) (F t) good (a t) (b t) i j c d)
    (hr : r ≤ 1)
    (ct : ∀ p, Nat.Prime p → good p → CasselsTate (c p) (d p) 0 0 0 (full p))
    (kum : ∀ p, Nat.Prime p → good p → Kummer 0 (full p) (rank p) (sha p) (phiSha p))
    (par : ∀ p, Nat.Prime p → good p → r = 1 → FiniteShaParity (sha p))
    (sgn : ∀ p, Nat.Prime p → good p → SignLaw 0 0 (c p) (d p) (sign p))
    (rh : ∀ t, GRH (ζ t))
    (est : ∀ t g, ∃ s, ChebotarevShortWindow (ζ t) (primeClass good (F t) g) s N X H)
    (hX : 0 < X) (size : (4*H)^2 * Real.log (2*N*X)^4 < X) :
    ∃ t g, (∃ p : ℕ, p.Prime ∧ primeClass good (F t) g p ∧ X/2 < p ∧ (p : ℝ) ≤ X) ∧
      ∀ p : ℕ, p.Prime → primeClass good (F t) g p → c p + d p = r ∧
        full p = r ∧ rank p = r ∧ sha p = 0 ∧ phiSha p = 0 ∧ sign p = (-1 : ℤ)^r := by
  obtain ⟨t,ht⟩ := (old_iff dims).mp genericOK
  exact ⟨t, short_twist (charts t) hr ht ct kum par sgn (rh t) (est t) hX size⟩

end OldPlaces

end OddPrimeSelmerLifting

import OddPrimeSelmerLifting.Laurent
import OddPrimeSelmerLifting.GenusZero.Charts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddPrimeSelmerLifting.GenusZero

namespace OldPlaces
open Matrix Finset

variable {I J : Type} [Fintype I] [Fintype J] {k ℓ : ℕ} [Fact ℓ.Prime]

def generic (A : Matrix I J (ZMod ℓ)) (u : Fin k → I → (ZMod ℓ)) (v : Fin k → J → (ZMod ℓ))
    (z : Fin k → (LaurentSeries (ZMod ℓ))) := (pencil (A.map (algebraMap (ZMod ℓ) (LaurentSeries (ZMod ℓ))))
      (fun i => algebraMap _ _ ∘ u i) (fun i => algebraMap _ _ ∘ v i) z).rank

def Dimensions (A : Matrix I J (ZMod ℓ)) (u : Fin k → I → (ZMod ℓ)) (v : Fin k → J → (ZMod ℓ))
    (a b : (Fin k → (ZMod ℓ)) → ℕ) (m n : ℕ) :=
  ∀ t, a t + (pencil A u v t).rank = m ∧ b t + (pencil A u v t).rank = n

variable {A : Matrix I J (ZMod ℓ)} {u : Fin k → I → (ZMod ℓ)} {v : Fin k → J → (ZMod ℓ)}
  {a b : (Fin k → (ZMod ℓ)) → ℕ} {m n r : ℕ}

/-- Both orientations and their transposes are covered by a monotone cost. -/
theorem old_count (dims : Dimensions A u v a b m n)
    {cost : ℕ → ℕ → ℕ} (mono : ∀ {i j s t}, i ≤ s → j ≤ t → cost i j ≤ cost s t)
    {z : Fin k → (LaurentSeries (ZMod ℓ))} (h : cost (m - generic A u v z) (n - generic A u v z) ≤ r) :
    (ℓ-1)^k ≤ #{t : Fin k → (ZMod ℓ) | cost (a t) (b t) ≤ r} := by
  have g := laurent_count A u v z le_rfl
  refine g.trans (card_le_card ?_)
  intro t ht
  have e : generic A u v z ≤ (pencil A u v t).rank := (mem_filter.mp ht).2.1
  obtain ⟨ha,hb⟩ := dims t
  exact mem_filter.mpr ⟨mem_univ _, le_trans (mono (by omega) (by omega)) h⟩

theorem old_iff (dims : Dimensions A u v a b m n)
    {cost : ℕ → ℕ → ℕ} (mono : ∀ {i j s t}, i ≤ s → j ≤ t → cost i j ≤ cost s t) :
    (∃ z, cost (m - generic A u v z) (n - generic A u v z) ≤ r) ↔
      ∃ t, cost (a t) (b t) ≤ r := by
  constructor
  · rintro ⟨z,h⟩
    have hp := pow_pos (Nat.sub_pos_of_lt (Fact.out : ℓ.Prime).one_lt) k
    obtain ⟨t,ht⟩ := card_pos.mp (hp.trans_le (old_count dims mono h))
    exact ⟨t, (mem_filter.mp ht).2⟩
  · rintro ⟨t,h⟩
    refine ⟨algebraMap (ZMod ℓ) (LaurentSeries (ZMod ℓ)) ∘ t, ?_⟩
    rw [generic, ← map_pencil, extension_rank]
    obtain ⟨ha,hb⟩ := dims t
    rwa [← ha, ← hb, Nat.add_sub_cancel, Nat.add_sub_cancel]

variable {G : (Fin k → (ZMod ℓ)) → Type} {B : Type} [∀ t, Group (G t)] [CommGroup B]
  {π : ∀ t, G t →* B} {F : ∀ t, ℕ → G t} {ζ : (Fin k → (ZMod ℓ)) → ℂ → ℂ}
  {good : ℕ → Prop} {c d full rank sha phiSha : ℕ → ℕ} {sign : ℕ → ℤ} {N X H : ℝ}

theorem all_k (odd : 3 ≤ ℓ) (dims : Dimensions A u v a b m n)
    (genericOK : ∃ z, excess (m - generic A u v z) (n - generic A u v z) ≤ r)
    (charts : ∀ t, ∀ i ≤ 1, ∀ j ≤ 1, Chart ℓ (π t) (F t) good (a t) (b t) i j c d)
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
  obtain ⟨t,ht⟩ := (old_iff dims (cost := excess)
    (by intros; unfold excess; omega)).mp genericOK
  exact ⟨t, short_twist odd (charts t) hr ht ct kum par sgn (rh t) (est t) hX size⟩

theorem torsion_all_k (dims : Dimensions A u v a b m n)
    (genericOK : ∃ z, torsionFloor (m - generic A u v z) (n - generic A u v z) ≤ r)
    (charts : ∀ t, ∀ j ≤ 1, TorsionChart ℓ (π t) (F t) good (a t) (b t) j c d)
    (hr : r ≤ 1)
    (ct : ∀ p, Nat.Prime p → good p → CasselsTate (c p) (d p) 1 0 1 (full p))
    (kum : ∀ p, Nat.Prime p → good p → Kummer 1 (full p) (rank p) (sha p) (phiSha p))
    (par : ∀ p, Nat.Prime p → good p → r = 1 → FiniteShaParity (sha p))
    (sgn : ∀ p, Nat.Prime p → good p → SignLaw 1 0 (c p) (d p) (sign p))
    (rh : ∀ t, GRH (ζ t))
    (est : ∀ t g, ∃ s, ChebotarevShortWindow (ζ t) (primeClass good (F t) g) s N X H)
    (hX : 0 < X) (size : (4*H)^2 * Real.log (2*N*X)^4 < X) :
    ∃ t g, (∃ p : ℕ, p.Prime ∧ primeClass good (F t) g p ∧ X/2 < p ∧ (p : ℝ) ≤ X) ∧
      ∀ p : ℕ, p.Prime → primeClass good (F t) g p → c p + d p = r+1 ∧
        full p = 1+r ∧ rank p = r ∧ sha p = 0 ∧ phiSha p = 0 ∧ sign p = (-1 : ℤ)^r := by
  obtain ⟨t,ht⟩ := (old_iff dims (cost := torsionFloor)
    (by intros; unfold torsionFloor; omega)).mp genericOK
  obtain ⟨g,hg⟩ := torsion_class (charts t) hr ht
  obtain ⟨_,he⟩ := est t g
  exact ⟨t,g,short_prime (rh t) he hX size, fun p pp hp =>
    ⟨hg p pp hp, minimal_rank (ct p pp hp.1) (kum p pp hp.1) (par p pp hp.1)
      (sgn p pp hp.1) hr (hg p pp hp)⟩⟩

end OldPlaces

end OddPrimeSelmerLifting.GenusZero

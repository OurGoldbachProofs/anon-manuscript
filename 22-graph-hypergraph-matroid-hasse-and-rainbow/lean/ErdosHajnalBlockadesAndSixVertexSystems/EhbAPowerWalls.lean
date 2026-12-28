import ErdosHajnalBlockadesAndSixVertexSystems.EhbAAmplify
import ErdosHajnalBlockadesAndSixVertexSystems.EhbAHeptagon
import ErdosHajnalBlockadesAndSixVertexSystems.EhbACyclePrimes
import ErdosHajnalBlockadesAndSixVertexSystems.EhbASplitVC

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

/-- The balanced product of the seven-cycle and its complement. -/
def heptagonPair : SimpleGraph (Fin 7 × Fin 7) :=
  lexGraph (SimpleGraph.cycleGraph 7) (SimpleGraph.cycleGraph 7)ᶜ

theorem heptagonPair_free :
    InducedFree (SimpleGraph.cycleGraph 5) heptagonPair :=
  lex_free cycle5_prime heptagon_free (pentagon_free_compl heptagon_free)

theorem heptagonPair_extrema :
    heptagonPair.cliqueNum = 6 ∧ heptagonPair.indepNum = 6 := by
  simp [heptagonPair, lex_cliqueNum, lex_indepNum, heptagon_extrema]

theorem pentagon_power_witness (k : ℕ) (hk : 0 < k) :
    ∃ G : SimpleGraph (Fin (49 ^ k)), InducedFree (SimpleGraph.cycleGraph 5) G ∧
      G.cliqueNum = 6 ^ k ∧ G.indepNum = 6 ^ k := by
  have h := lex_power heptagonPair k hk
  rw [Fintype.card_prod, Fintype.card_fin, heptagonPair_extrema.1, heptagonPair_extrema.2] at h
  obtain ⟨G, hω, hα, hf⟩ := h
  exact ⟨G, hf _ _ cycle5_prime heptagonPair_free, hω, hα⟩

theorem pentagon_scaled_ceiling {c C : ℝ} {N : ℕ}
    (hs : ScaledEH (SimpleGraph.cycleGraph 5) c C N) :
    c ≤ Real.log 6 / Real.log 49 := by
  have h := prime_scaled_bound cycle5_prime heptagonPair_free (by simp) hs
  simpa [homNum_eq, heptagonPair_extrema] using h

theorem pentagon_ceiling_lt_half : Real.log 6 / Real.log 49 < 1 / 2 := by
  rw [div_lt_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 49)) (by norm_num),
    one_mul, mul_comm, ← Nat.cast_ofNat (n := 2), ← Real.log_pow]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- The same pentagon powers avoid every prime six-vertex graph and its
complement simultaneously. -/
theorem prime_six_power_witness (k : ℕ) (hk : 0 < k) :
    ∃ G : SimpleGraph (Fin (5 ^ k)), G.cliqueNum = 2 ^ k ∧ G.indepNum = 2 ^ k ∧
      ∀ H : SimpleGraph (Fin 6), IsPrime H → InducedFree H G ∧ InducedFree Hᶜ G := by
  have h := lex_power (SimpleGraph.cycleGraph 5) k hk
  rw [Fintype.card_fin, cycle5_extrema.1, cycle5_extrema.2] at h
  obtain ⟨G, hω, hα, hf⟩ := h
  exact ⟨G, hω, hα, fun H hp =>
    ⟨hf _ _ hp (cycle5_avoids_six _), hf _ _ (prime_complement.mpr hp) (cycle5_avoids_six _)⟩⟩

theorem cycle6_prism_power_witness (k : ℕ) (hk : 0 < k) :
    ∃ G : SimpleGraph (Fin (5 ^ k)), G.cliqueNum = 2 ^ k ∧ G.indepNum = 2 ^ k ∧
      InducedFree (SimpleGraph.cycleGraph 6) G ∧ InducedFree (SimpleGraph.cycleGraph 6)ᶜ G := by
  obtain ⟨G, hω, hα, hf⟩ := prime_six_power_witness k hk
  exact ⟨G, hω, hα, hf _ cycle6_prime⟩

theorem prime_six_ceiling {H : SimpleGraph (Fin 6)} {c C : ℝ} {N : ℕ}
    (hp : IsPrime H) (hs : ScaledEH H c C N) :
    c ≤ Real.log 2 / Real.log 5 :=
  pentagon_upper (prime_scaled_exact hp hs) (cycle5_avoids_six _)

end Ehb

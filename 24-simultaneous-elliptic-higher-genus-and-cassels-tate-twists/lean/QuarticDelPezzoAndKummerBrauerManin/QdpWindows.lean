module
public import QuarticDelPezzoAndKummerBrauerManin.QdpInterfaces
public import QuarticDelPezzoAndKummerBrauerManin.QdpCompression

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

theorem available (d : CountData) (h : ChebotarevEstimate d) (bad : Finset ℕ)
    (cap : d.ratio * bad.card + d.err < d.main) :
    ∃ q ∈ d.primes, q ∉ bad ∧ Nat.Prime q ∧ q ≤ d.x := by
  have lower := (abs_le.mp h).1
  have hn : bad.card < d.primes.card := by
    by_contra! he
    have hle := mul_le_mul_of_nonneg_left (show (d.primes.card : ℝ) ≤ bad.card by
      exact_mod_cast he) d.positive.le
    linarith
  obtain ⟨q,hq,hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hn
  exact ⟨q,hq,hb,d.prime q hq,d.bound q hq⟩

theorem window_norm {G : Type} [Group G] [Fintype G] (A : Action G) (t : Slot)
    (y : Word →ₗ[Bit] Bit) (d : G → CountData) (F : ℕ → G) (bad : Finset ℕ) (bound : ℕ)
    (hbnd : ∀ g, (d g).x ≤ bound)
    (hc : ∀ g q, q ∈ (d g).primes → ∃ u, F q = u*g*u⁻¹)
    (he : ∀ g, ChebotarevEstimate (d g))
    (cap : ∀ g, (d g).ratio * bad.card + (d g).err < (d g).main) :
    (∀ a ∈ code A t, y a = 0) ↔ ∃ q, q ∉ bad ∧ Nat.Prime q ∧ q ≤ bound ∧
      ∀ a : blocks A t, y a.val = normRow A (F q) a.val := by
  rw [norm_syndrome]
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨q,hq,hb,hp,hx⟩ := available _ (he g) bad (cap g)
    obtain ⟨u,hu⟩ := hc g q hq
    refine ⟨q,hb,hp,?_,fun a => ?_⟩
    · exact hx.trans (hbnd g)
    · rw [hu,norm_conj A t u g a,hg]
  · rintro ⟨q,_,_,_,h⟩
    exact ⟨F q,h⟩

end Qdp

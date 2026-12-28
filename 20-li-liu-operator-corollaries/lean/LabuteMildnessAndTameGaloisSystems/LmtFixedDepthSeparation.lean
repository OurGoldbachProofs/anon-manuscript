import LabuteMildnessAndTameGaloisSystems.LmtFreeRow
import LabuteMildnessAndTameGaloisSystems.LmtClockBarrier
import LabuteMildnessAndTameGaloisSystems.LmtTwinGeneration

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

theorem local_separation (p c d : ℕ) [Fact p.Prime] :
    ∃ q : Places d → ℕ, TameTuple p q ∧ ∃ m,
    (∀ i : Places d, i ≠ some none → 1 * inertia p c m i * 1⁻¹ = inertia p c m i ^ q i) ∧
    ∀ x y : Places d → twin p c m d, Subgroup.closure (Set.range x) = ⊤ → ¬ Rows x y q := by
  obtain ⟨q,hq,he⟩ := distinct_primes (Places d) p (periodBound p c d)
    (Fact.out : p.Prime).pos (show 0 < Nat.card (Ambient p c 0 d) from Nat.card_pos)
  let B := ∏ i, (q i - 1)
  have hb : 0 < B := Finset.prod_pos fun i _ => Nat.sub_pos_of_lt (hq.2 i).1.one_lt
  have ht : B < p^B := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le B)
  refine ⟨q,hq,B,one_free_row B q he,fun x y hx =>
    no_shallow_basis (Nat.not_dvd_of_pos_of_lt hb ht) x y q hx ?_ (fun i => (hq.2 i).1.pos)⟩
  exact fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

end LabuteMildnessAndTameGaloisSystems

end

import LabuteMildnessAndTameGaloisSystems.LmtLocalRows
import LabuteMildnessAndTameGaloisSystems.LmtTwinMaps
import LabuteMildnessAndTameGaloisSystems.LmtTwinOrder

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

def periodBound (p c d : ℕ) := Nat.card (Ambient p c 0 d)

theorem off_clock {p c d : ℕ} [Fact p.Prime] (m : ℕ) (i : Places d) (hi : i ≠ some none) :
    inertia p c m i ^ periodBound p c d = 1 := by
  have h : letter p c 0 i ^ periodBound p c d = 1 := pow_card_eq_one'
  apply Subtype.ext
  change letter p c m i ^ periodBound p c d = (1 : Ambient p c m d)
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · rw [Prod.pow_fst]
    have z := congrArg Prod.fst h
    rw [Prod.pow_fst] at z
    exact z
  · rw [Prod.pow_snd, Prod.pow_fst]
    have z := congrArg (fun u => u.2.1) h
    simp only [Prod.pow_snd, Prod.pow_fst] at z
    exact z
  · rw [Prod.pow_snd, Prod.pow_snd, Prod.pow_fst]
    have z := congrArg (fun u => u.2.2.1) h
    simp only [Prod.pow_snd, Prod.pow_fst] at z
    exact z
  · rw [Prod.pow_snd, Prod.pow_snd, Prod.pow_snd]
    change (Multiplicative.ofAdd (if i = some none then 1 else 0) : Multiplicative (ZMod (p^m))) ^ _ = 1
    simp only [hi,↓reduceIte]
    exact one_pow _

theorem one_free_row {p c d : ℕ} [Fact p.Prime] (m : ℕ) (q : Places d → ℕ)
    (hq : ∀ i, q i ≡ 1 [MOD periodBound p c d]) (i : Places d) (hi : i ≠ some none) :
    1 * inertia p c m i * 1⁻¹ = inertia p c m i ^ q i :=
  power_row _ (hq i) (off_clock m i hi)

end LabuteMildnessAndTameGaloisSystems

end

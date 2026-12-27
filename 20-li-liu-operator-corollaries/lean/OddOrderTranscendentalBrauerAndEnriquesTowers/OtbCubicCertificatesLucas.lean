import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbCubicLocalFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Cubic


/-- Binary powering, with one modular reduction per bit. -/
def residue (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, n => ((residue m a k (n/2))^2 * a^(n%2)) % m

theorem residue_correct (m a : ℕ) {k n : ℕ} (h : n < 2^k) :
    a^n ≡ residue m a k n [MOD m] := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at h
    rw [show n = 0 by omega, pow_zero, residue]
  | succ k ih =>
    rw [pow_succ] at h
    have hi := ih (n := n/2) (by omega)
    have he := (hi.pow 2).mul_right (a^(n%2))
    rw [← pow_mul, ← pow_add, show n/2*2+n%2=n by omega] at he
    exact he.trans (Nat.mod_modEq _ _).symm

def lucasCheck (m a k : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  ((fs.map fun z => z.1 ^ z.2).prod == m-1) &&
  (residue m a k (m-1) == 1) &&
  fs.all (fun z => residue m a k ((m-1)/z.1) % m != 1 % m)

theorem lucas_certificate {m : ℕ} (a k : ℕ) (fs : List (ℕ × ℕ)) (hm : m-1 < 2^k)
    (hfs : ∀ z ∈ fs, z.1.Prime) (hcheck : lucasCheck m a k fs = true) : m.Prime := by
  simp only [lucasCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne] at hcheck
  obtain ⟨⟨hprod,hpow⟩,hd⟩ := hcheck
  apply lucas_primality m (a : ZMod m)
  · rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod m), ZMod.natCast_eq_natCast_iff]
    exact (residue_correct m a hm).trans (by rw [hpow])
  intro p hp h
  rw [← hprod] at h
  obtain ⟨x,hx,hpx⟩ := (Nat.prime_iff.mp hp).dvd_prod_iff.mp h
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  have he := (Nat.prime_dvd_prime_iff_eq hp (hfs z hz)).mp (hp.dvd_of_dvd_pow hpx)
  rw [he, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod m), Ne, ZMod.natCast_eq_natCast_iff]
  intro h'
  exact hd z hz ((residue_correct m a ((Nat.div_le_self _ z.1).trans_lt hm)).symm.trans h')

theorem prefix_places {L : List ℕ} {X H k : ℕ} (hk : k ≤ L.length) (hp : Places L)
    (hn : L.Nodup) (hw : ∀ q ∈ L, X < q ∧ q ≤ X + H) :
    Places (L.take k) ∧ (L.take k).Nodup ∧ (L.take k).length = k ∧
      ∀ q ∈ L.take k, X < q ∧ q ≤ X + H :=
  ⟨fun q hq => hp q (List.mem_of_mem_take hq), hn.sublist (List.take_sublist _ _),
    List.length_take_of_le hk, fun q hq => hw q (List.mem_of_mem_take hq)⟩

end Cubic
end OddOrderTranscendentalBrauerAndEnriquesTowers
end

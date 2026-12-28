import ZariskiCancellationCharZeroDimThree.ZczVLinear

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Rees

variable {k : Type} [Field k]
variable {D : Derivation k (Cubic.Three k) (Cubic.Three k)} {e : ℕ}
  {E : Derivation k (R k) (R k)}

theorem intertwine_iterate
    (hE : ∀ (u : kˣ) (a : R k), atUnit k u (E a) =
      (algebraMap k (Cubic.Three k) (u : k))^e * D (atUnit k u a))
    (u : kˣ) (n : ℕ) (a : R k) :
    atUnit k u ((E^[n]) a) =
      (algebraMap k (Cubic.Three k) (u : k))^(e*n) * (D^[n]) (atUnit k u a) := by
  induction n with
  | zero => rw [mul_zero, pow_zero, one_mul]; rfl
  | succ n ih =>
    have hc : D ((algebraMap k (Cubic.Three k) (u : k))^(e*n)) = 0 := by
      rw [← map_pow, Derivation.map_algebraMap]
    rw [Function.iterate_succ_apply', hE, ih, Derivation.leibniz, hc, smul_zero, add_zero,
      smul_eq_mul, Function.iterate_succ_apply', Nat.mul_succ, pow_add, mul_comm _ (_^e), mul_assoc]

variable [CharZero k]

theorem killed_eigenvector (hD : IsLND D)
    (hE : ∀ (u : kˣ) (a : R k), atUnit k u (E a) =
      (algebraMap k (Cubic.Three k) (u : k))^e * D (atUnit k u a))
    {a : R k} (b : Cubic.Three k)
    (ha : ∀ u : kˣ, ∃ c : k, atUnit k u a = algebraMap k _ c * b) :
    ∃ n : ℕ, (E^[n]) a = 0 := by
  obtain ⟨n, hn⟩ := hD b
  refine ⟨n, atUnit_joint_zero fun u => ?_⟩
  obtain ⟨c, hc⟩ := ha u
  rw [intertwine_iterate hE, hc, lnd_iterate_mul_const _ (D.map_algebraMap c), hn,
    mul_zero, mul_zero]

theorem lifted_isLND (hD : IsLND D)
    (hE : ∀ (u : kˣ) (a : R k), atUnit k u (E a) =
      (algebraMap k (Cubic.Three k) (u : k))^e * D (atUnit k u a)) :
    IsLND E := by
  refine inductionR k (fun a => ∃ n : ℕ, (E^[n]) a = 0)
    (fun c => ⟨1, E.map_algebraMap c⟩) ?_ ?_ ?_ ?_ ?_
    (fun _ _ => lnd_add_killed) (fun _ _ => lnd_mul_killed)
  · exact killed_eigenvector hD hE 1 fun u => ⟨u, by rw [atUnit_P, mul_one]⟩
  · exact killed_eigenvector hD hE (X₀ k) fun u => ⟨↑(u⁻¹), atUnit_X k u⟩
  · exact killed_eigenvector hD hE (Y₀ k) fun u => ⟨1, by rw [atUnit_Y, map_one, one_mul]⟩
  · exact killed_eigenvector hD hE (Z₀ k) fun u => ⟨(u : k)^2, by rw [atUnit_Z, map_pow]⟩
  · exact killed_eigenvector hD hE (T₀ k) fun u => ⟨1, by rw [atUnit_T, map_one, one_mul]⟩

/-- Existence of a common pole-clearing order and a locally nilpotent lift. -/
theorem exists_lift (hD : IsLND D) :
    ∃ e : ℕ, ∃ E : Derivation k (R k) (R k), IsLND E ∧ ∀ (u : kˣ) (a : R k),
      atUnit k u (E a) =
        (algebraMap k (Cubic.Three k) (u : k))^e * D (atUnit k u a) := by
  obtain ⟨m, hm⟩ := common_order D
  exact ⟨m, liftedDerivation D m hm, lifted_isLND hD (lifted_spec hm), lifted_spec hm⟩

end ZariskiCancellationCharZeroDimThree.Rees

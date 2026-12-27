import ListEdgeColoringPfaffianAndBurnsideSystems.LecRescale

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

namespace Layers
variable {p : ℕ} [Fact p.Prime]

theorem identity_trace (p : ℕ) [Fact p.Prime] :
    fixedSum (0 : F p) 0 0 = ∑ c : Board p, weight c := by
  classical
  unfold fixedSum
  exact Fintype.sum_congr _ _ fun c => ite_eq_left ((move_fixed _ _ _ _).mp (stay c))

def nz (x : F p) : ℤ := if x = 0 then 0 else 1

theorem nz_mass (p : ℕ) [Fact p.Prime] : ∑ x : F p, nz x = (p : ℤ) - 1 := by
  have hp := (Fact.out : Nat.Prime p).pos
  simp [nz, Finset.sum_ite, Finset.filter_ne', F, ZMod.card, Finset.card_erase_of_mem,
    Int.natCast_sub hp]

theorem trace_cases (hp : Odd p) (a b t : F p) :
    fixedSum a b t =
      (if a = 0 then if b = 0 then if t = 0 then ∑ c : Board p, weight c else 0 else 0 else 0) +
      nz a * (nz b * (nz t * fixedSum (1 : F p) 1 1)) := by
  by_cases h : a = 0 ∧ b = 0 ∧ t = 0
  · obtain ⟨rfl,rfl,rfl⟩ := h
    simp [identity_trace, nz]
  by_cases k : a ≠ 0 ∧ b ≠ 0 ∧ t ≠ 0
  · simp [common_trace k.1 k.2.1 k.2.2, nz, k.1, k.2.1, k.2.2]
  have he : fixedSum a b t = 0 := Finset.sum_eq_zero fun c _ =>
    ite_eq_right (fun hc => k ((support hp hc).resolve_left h))
  rw [he]
  unfold nz
  split_ifs <;> simp_all

theorem burnside_cube (hp : Odd p) :
    (p : ℤ)^3 ∣ (∑ c : Board p, weight c) + ((p : ℤ) - 1)^3 * fixedSum (1 : F p) 1 1 := by
  have h := mass p
  have eq := Fintype.sum_congr _ _ (fun a => Fintype.sum_congr _ _ (fun b =>
    Fintype.sum_congr _ _ (trace_cases hp a b)))
  rw [eq] at h
  simp only [Finset.sum_add_distrib] at h
  have aux (r : ℤ) : (∑ a : F p, nz a * r) = ((p : ℤ) - 1) * r := by
    rw [← Finset.sum_mul, nz_mass]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_ite_eq'] at h
  simp only [← Finset.mul_sum, aux] at h
  convert h using 1
  ring

end Layers

end Lec

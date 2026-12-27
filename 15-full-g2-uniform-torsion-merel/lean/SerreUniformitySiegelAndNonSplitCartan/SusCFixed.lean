import SerreUniformitySiegelAndNonSplitCartan.SusCGeneration

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Cartan

open Matrix
variable {p : ℕ} [Fact p.Prime]

theorem upper_power {g : GL (Fin 2) (ZMod p)} (h : g ∈ borel (ZMod p))
    (hp : g ^ p = 1) : g = root 0 1 zero_ne_one (g.val 0 1) := by
  have hz : g.val 1 0 = 0 := h
  have hd : ∀ n : ℕ, (g ^ n).val 0 0 = g.val 0 0 ^ n ∧
      (g ^ n).val 1 1 = g.val 1 1 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hzn : (g ^ n).val 1 0 = 0 := (borel _).pow_mem h n
      simp only [pow_succ,Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two,hz,hzn,ih.1,ih.2,mul_zero,zero_mul,add_zero,zero_add,and_self]
  have hh := hd p
  simp [hp,ZMod.pow_card] at hh
  apply Units.ext
  rw [upper_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hz,hh.1.symm,hh.2.symm]

theorem conjugate_upper {g : GL (Fin 2) (ZMod p)} (h : orderOf g = p) :
    ∃ a, (MulAut.conj a).symm g ∈ borel (ZMod p) := by
  have hG : IsPGroup p (Subgroup.zpowers g) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers,h,pow_one])
  have hn : ¬p ∣ Nat.card (GL (Fin 2) (ZMod p) ⧸ borel (ZMod p)) := by
    rw [← Subgroup.index,borel_index,Nat.card_eq_fintype_card,ZMod.card,
      Nat.dvd_add_right (dvd_refl p)]
    exact (Fact.out : p.Prime).not_dvd_one
  obtain ⟨x,hx⟩ := hG.nonempty_fixed_point_of_prime_not_dvd_card _ hn
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
  have e := (hx ⟨g,Subgroup.mem_zpowers g⟩).symm
  change (QuotientGroup.mk a : GL (Fin 2) (ZMod p) ⧸ borel (ZMod p)) =
    QuotientGroup.mk (g * a) at e
  refine ⟨a,?_⟩
  change a⁻¹ * g * a ∈ borel (ZMod p)
  rw [mul_assoc]
  exact QuotientGroup.eq.mp e

end SerreUniformitySiegelAndNonSplitCartan.Cartan

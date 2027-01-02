import LogFreeHybridLargeSieve.CoreLemmasGram
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace LogFreeHybridLargeSieve

theorem conductorLaw : Conductors := by
  classical
  intro q a b hq hu
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨ha,hb⟩ := Nat.coprime_mul_iff_left.mp hu
  let F := fun χ : DirichletCharacter ℂ q => (χ a * star (χ b)).re
  have part (d : ℕ) (hd : d ∈ q.divisors) :
      primitive a b d = ∑ χ : DirichletCharacter ℂ q, if χ.conductor = d then F χ else 0 := by
    have dv := Nat.dvd_of_mem_divisors hd
    have hn := (Nat.pos_of_mem_divisors hd).ne'
    let : NeZero d := ⟨hn⟩
    unfold primitive
    rw [dite_eq_right hn]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun χ _ => DirichletCharacter.changeLevel dv χ) ?_ ?_ ?_ ?_
    · intro χ hχ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [DirichletCharacter.conductor_changeLevel]; exact (Finset.mem_filter.mp hχ).2⟩
    · exact fun _ _ _ _ e => DirichletCharacter.changeLevel_injective dv e
    · intro χ hχ
      have e := (Finset.mem_filter.mp hχ).2
      subst d
      exact ⟨χ.primitiveCharacter, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, χ.primitiveCharacter_isPrimitive⟩, χ.changeLevel_primitiveCharacter⟩
    · intro χ _
      have ea := χ.changeLevel_eq_cast_of_dvd' dv (Nat.isCoprime_iff_coprime.mpr ha)
      have eb := χ.changeLevel_eq_cast_of_dvd' dv (Nat.isCoprime_iff_coprime.mpr hb)
      simp only [Int.cast_natCast] at ea eb
      unfold F
      rw [ea, eb]
  change (∑ d ∈ q.divisors, primitive a b d) = _
  rw [Finset.sum_congr rfl part, Finset.sum_comm]
  have mem (χ : DirichletCharacter ℂ q) : χ.conductor ∈ q.divisors :=
    Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,hq.ne'⟩
  simp only [Finset.sum_ite_eq, mem, ite_true]
  have e := orthogonal (b : ZMod q) a ((ZMod.isUnit_iff_coprime _ _).mpr hb)
  have inv (χ : DirichletCharacter ℂ q) : χ (b : ZMod q)⁻¹ = star (χ b) := by
    rw [MulChar.star_apply', MulChar.inv_apply]
    change χ ((↑(ZMod.unitOfCoprime b hb) : ZMod q)⁻¹) =
      χ (Ring.inverse (↑(ZMod.unitOfCoprime b hb) : ZMod q))
    rw [ZMod.inv_coe_unit, Ring.inverse_unit]
  have iff : q ∣ (a-b : ℤ).natAbs ↔ (b : ZMod q) = a := by
    rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_eq_zero, eq_comm]
  unfold F
  rw [← Complex.re_sum]
  simp_rw [inv, mul_comm (star _)] at e
  rw [e]
  simp only [iff]
  split <;> simp
end LogFreeHybridLargeSieve

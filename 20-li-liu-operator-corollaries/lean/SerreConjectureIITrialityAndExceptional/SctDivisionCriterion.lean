import SerreConjectureIITrialityAndExceptional.SctTitsAdjoint

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreConjectureIITrialityAndExceptional.Tits

variable {K : Type} [Field K]

variable {A : Type} [DivisionRing A] [Algebra K A] (C : Cubic K A)

theorem rank_one_forces_norm (t : K) (ht : t ≠ 0)
    (dn : ∀ a, C.N a = 0 → a = 0) (X : J A) (hx : X ≠ 0) (he : sharp C t X = 0) :
    ∃ u : A, u ≠ 0 ∧ C.N u = t := by
  obtain ⟨a,b,c⟩ := X
  have ha : C.adj a = b*c := sub_eq_zero.mp (congrArg Prod.fst he)
  have hb : t • C.adj b = c*a := sub_eq_zero.mp (congrArg (fun Y : J A => Y.2.2) he)
  have hc : t⁻¹ • C.adj c = a*b := sub_eq_zero.mp (congrArg (fun Y : J A => Y.2.1) he)
  have h : C.N a = t * C.N b := by
    apply smul_left_injective K (one_ne_zero : (1 : A) ≠ 0)
    dsimp only
    rw [← C.mulL, ha, mul_assoc, ← hb, mul_smul_comm, C.mulR, smul_smul]
  have nb : b ≠ 0 := by
    intro z
    have za : a = 0 := dn _ (by
      apply smul_left_injective K (one_ne_zero : (1 : A) ≠ 0)
      dsimp only
      rw [← C.mulL, ha, z, zero_mul, zero_mul, zero_smul])
    have zc : c = 0 := dn _ (by
      apply smul_left_injective K (one_ne_zero : (1 : A) ≠ 0)
      dsimp only
      rw [← C.mulL, zero_smul]
      rw [z,mul_zero] at hc
      rw [(smul_eq_zero.mp hc).resolve_left (inv_ne_zero ht), zero_mul])
    exact hx (by rw [za,z,zc]; rfl)
  have ab : C.N (a*b⁻¹) = t := by
    apply mul_right_cancel₀ (mt (dn b) nb)
    rw [← C.mult, mul_assoc, inv_mul_cancel₀ nb, mul_one,h]
  exact ⟨_, mul_ne_zero (fun e => by
    rw [e,zero_mul] at ab
    have k := C.hom 0 (1 : A)
    simp at k
    exact ht (ab.symm.trans k)) (inv_ne_zero nb), ab⟩

theorem division (t : K) (ht : t ≠ 0) (dn : ∀ a, C.N a = 0 → a = 0)
    (hn : ¬ ∃ u : A, u ≠ 0 ∧ C.N u = t) (X : J A) (hx : X ≠ 0) : norm C t X ≠ 0 := by
  intro h
  obtain ⟨Y,hy,e⟩ := rank_one_of_null C t ht X hx h
  exact hn (rank_one_forces_norm C t ht dn Y hy e)

end SerreConjectureIITrialityAndExceptional.Tits

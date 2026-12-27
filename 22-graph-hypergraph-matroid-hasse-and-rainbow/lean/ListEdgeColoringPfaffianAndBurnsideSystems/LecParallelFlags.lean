import ListEdgeColoringPfaffianAndBurnsideSystems.LecAffineRows

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Wide


variable {m d : ℕ} (J : Anti.I m ≃ Option (Fin d)) (r : ℕ)

def extraFlags : (Fin m × Fin r) × Bool ≃ Option (Fin d) × Fin r :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
    ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr J (Equiv.refl _))))

/-- The original complete graph, with r distinct additional copies of every
edge in the perfect matching encoded by J. -/
def flags : Sign.Flags (Complete.Edge d ⊕ Fin m × Fin r) (Option (Fin d)) (d+r) :=
  (Equiv.sumProdDistrib _ _ _).trans
    ((Equiv.sumCongr (Complete.flags d) (extraFlags J r)).trans
      ((Equiv.prodSumDistrib _ _ _).symm.trans (Equiv.prodCongr (Equiv.refl _) finSumFinEquiv)))

theorem flags_left (e : Complete.Edge d) (b : Bool) :
    flags J r (.inl e,b) = ((Complete.flags d (e,b)).1,
      finSumFinEquiv (Sum.inl (Complete.flags d (e,b)).2)) := rfl

theorem flags_right (y : Fin m × Fin r) (b : Bool) :
    flags J r (.inr y,b) = (J (y.1,b),finSumFinEquiv (Sum.inr y.2)) := rfl

@[simp] theorem target_left (e : Complete.Edge d) (b : Bool) :
    Skew.target J (flags J r) (.inl e) b = Minus.ends J e b := rfl

@[simp] theorem target_right (y : Fin m × Fin r) (b : Bool) :
    Skew.target J (flags J r) (.inr y) b = (y.1,b) := J.symm_apply_apply _

theorem port_left (v : Option (Fin d)) (i : Fin d) :
    Sign.port (flags J r) v (finSumFinEquiv (.inl i)) = .inl (Sign.port (Complete.flags d) v i) := by
  simp [Sign.port,flags]

theorem port_right (v : Option (Fin d)) (k : Fin r) :
    Sign.port (flags J r) v (finSumFinEquiv (.inr k)) = .inr ((J.symm v).1,k) := by
  simp [Sign.port,flags,extraFlags]

theorem port_injective (v : Option (Fin d)) :
    Function.Injective (Sign.port (flags J r) v) := by
  intro i j h
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;> simp only [port_left,port_right] at h
  · exact congrArg (fun a => finSumFinEquiv (.inl a)) (Complete.port_injective v (Sum.inl.inj h))
  · cases h
  · cases h
  exact congrArg (fun a => finSumFinEquiv (.inr a)) (Prod.mk.inj (Sum.inr.inj h)).2

end Lec.Wide


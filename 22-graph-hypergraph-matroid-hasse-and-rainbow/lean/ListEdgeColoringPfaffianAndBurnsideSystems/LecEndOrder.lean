import ListEdgeColoringPfaffianAndBurnsideSystems.LecSkewSequence
import ListEdgeColoringPfaffianAndBurnsideSystems.LecCompleteIncidence
import ListEdgeColoringPfaffianAndBurnsideSystems.LecAntiMarker

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

namespace Minus
variable {m d : ℕ} (J : Anti.I m ≃ Option (Fin d))

abbrev ends := Skew.target J (Complete.flags d)

def idx (hd : d+1 = 2*m) : Anti.I m ≃ Fin (2*m) :=
  ((J.trans finSuccEquivLast.symm).trans (finCongr hd)).trans Fin.revPerm

theorem oriented (hd : d+1 = 2*m) (e : Complete.Edge d) :
    idx J hd (ends J e true) < idx J hd (ends J e false) := by
  simp only [idx, ends, Skew.target, Equiv.trans_apply, Fin.revPerm_apply,
    Fin.rev_lt_rev, finCongr_apply, Fin.cast_lt_cast, Equiv.apply_symm_apply]
  change finSuccEquivLast.symm (some e.val.1) <
    finSuccEquivLast.symm (if e.val.1 = e.val.2 then none else some e.val.2)
  split
  · simp
  next h => simpa using lt_of_le_of_ne e.property h

theorem incident (x : Anti.I m) (e : Complete.Edge d) :
    Complete.Incident (J x) e ↔ ∃ b, ends J e b = x := by
  constructor
  · rintro ⟨i, hi⟩
    let z := (Complete.flags d).symm (J x,i)
    have hz : z.1 = e := hi
    refine ⟨z.2, ?_⟩
    rw [← hz]
    change J.symm (Complete.flags d z).1 = x
    simp [z]
  rintro ⟨b, rfl⟩
  refine ⟨(Complete.flags d (e,b)).2, ?_⟩
  simp [Sign.port, ends, Skew.target]

theorem arrow {x y : Anti.I m} (h : x ≠ y) :
    ∃! z : Complete.Edge d × Bool, ends J z.1 z.2 = x ∧ ends J z.1 (!z.2) = y := by
  obtain ⟨e, ⟨hx, hy⟩, he⟩ := Complete.complete _ _ (J.injective.ne h)
  obtain ⟨b, hb⟩ := (incident J x e).mp hx
  obtain ⟨c, hc⟩ := (incident J y e).mp hy
  have bc : c = !b := by
    have hn : b ≠ c := fun q => h (hb.symm.trans ((congrArg _ q).trans hc))
    cases b <;> cases c <;> simp_all
  subst c
  refine ⟨(e,b), ⟨hb,hc⟩, ?_⟩
  rintro ⟨f,a⟩ ⟨ha,hna⟩
  have hf := he f ⟨(incident J x f).mpr ⟨a,ha⟩, (incident J y f).mpr ⟨!a,hna⟩⟩
  subst f
  have hn : a ≠ !b := fun q => h (ha.symm.trans ((congrArg (ends J e) q).trans hc))
  have hab : a = b := by cases a <;> cases b <;> simp_all
  rw [hab]

end Minus

end Lec

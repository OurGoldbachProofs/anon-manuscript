import ListEdgeColoringPfaffianAndBurnsideSystems.LecEndOrder

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

namespace Minus
variable {m d : ℕ} (J : Anti.I m ≃ Option (Fin d))

theorem ordered_product (hd : d+1 = 2*m) {R : Type} [CommMonoid R]
    (f : Anti.I m → Anti.I m → R) :
    (∏ e, f (ends J e true) (ends J e false)) =
      ∏ a : Fin (2*m), ∏ b ∈ Finset.Ioi a,
        f ((idx J hd).symm a) ((idx J hd).symm b) := by
  let r := idx J hd
  rw [Finset.prod_sigma']
  refine Finset.prod_bij (fun e _ => ⟨r (ends J e true), r (ends J e false)⟩)
    (fun e _ => Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr (oriented J hd e)⟩)
    ?_ ?_ ?_
  · intro e _ g _ eq
    have h := (oriented J hd g).ne
    have hne : ends J g true ≠ ends J g false := fun q => h (congrArg r q)
    have ha : ends J e true = ends J g true := r.injective (congrArg Sigma.fst eq)
    have hb : ends J e false = ends J g false :=
      r.injective (congrArg (fun z : Σ _ : Fin (2*m), Fin (2*m) => z.2) eq)
    have q : (e,true) = (g,true) := (arrow J hne).unique ⟨ha,hb⟩ ⟨rfl,rfl⟩
    exact congrArg Prod.fst q
  · rintro ⟨a,b⟩ hab
    have h : a < b := Finset.mem_Ioi.mp (Finset.mem_sigma.mp hab).2
    obtain ⟨⟨e,c⟩,⟨he,hf⟩,_⟩ := arrow J (r.symm.injective.ne h.ne)
    have he' : r (ends J e c) = a := r.eq_symm_apply.mp he
    have hf' : r (ends J e (!c)) = b := r.eq_symm_apply.mp hf
    cases c
    · have hh : r (ends J e true) < r (ends J e false) := oriented J hd e
      change r (ends J e true) = b at hf'
      rw [he', hf'] at hh
      exact (h.not_ge hh.le).elim
    refine ⟨e, Finset.mem_univ _, ?_⟩
    change r (ends J e false) = b at hf'
    rw [he', hf']
  intro e _
  simp [r]

end Minus

end Lec

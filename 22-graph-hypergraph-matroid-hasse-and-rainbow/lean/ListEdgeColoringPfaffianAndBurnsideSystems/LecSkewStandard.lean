import ListEdgeColoringPfaffianAndBurnsideSystems.LecSkewIncidence
import ListEdgeColoringPfaffianAndBurnsideSystems.LecSkewNormal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Skew


variable {R : Type} [CommRing R] {m : ℕ}

def pairSystem (m : ℕ) (i : Fin m) (b : Bool) : Slots m := (i,b)

theorem standard_incidence :
    standard R m = incidence (pairSystem m) (fun _ => (1 : R)) := by
  ext ⟨i,b⟩ ⟨j,c⟩
  rw [std_apply, incidence, Matrix.of_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · cases b <;> cases c <;> simp [pairSystem, eps, elementary]
  intro k _ hki
  simp [pairSystem, hki]

theorem pairSystem_perm (σ : Equiv.Perm (Fin m)) :
    parityOf R (endpoints (pairSystem m) σ) = 1 := by
  change parityOf R (Equiv.prodCongr σ (Equiv.refl Bool)) = 1
  rw [parity_of_perm, Lec.Sign.pairs_sign, map_one]

theorem pairSystem_bad (f : Fin m → Fin m) (h : ¬Function.Bijective f) :
    parityOf R (endpoints (pairSystem m) f) = 0 := by
  apply parity_of_bad
  intro he
  apply h
  refine Finite.injective_iff_bijective.mp (fun i j hij => ?_)
  exact (Prod.mk.inj (he.1 (a₁ := (i,false)) (a₂ := (j,false)) (Prod.ext hij rfl))).1

theorem standard_raw :
    raw (standard R m) = (2 : R) ^ m * m.factorial := by
  rw [standard_incidence, raw_incidence]
  simp only [Finset.prod_const_one, mul_one]
  let f := fun σ : Equiv.Perm (Fin m) => (σ : Fin m → Fin m)
  have hi : Function.Injective f := fun _ _ h => Equiv.ext (congrFun h)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))
    (f := fun a => parityOf R (endpoints (pairSystem m) a)) ?_,
    Finset.sum_image hi.injOn]
  · simp [f, pairSystem_perm, Fintype.card_perm]
  intro a _ ha
  exact pairSystem_bad a fun hb => ha
    (Finset.mem_image.mpr ⟨Equiv.ofBijective a hb,Finset.mem_univ _,rfl⟩)

end Lec.Skew


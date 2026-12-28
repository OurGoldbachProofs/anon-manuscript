module
public import QuarticDelPezzoAndKummerBrauerManin.QdpEndpoint
public import QuarticDelPezzoAndKummerBrauerManin.QdpLaurent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

variable {G K : Type} [Group G] [Fintype G] [Field K] [CharP K 2]
  (A : Action G) (t : Slot)

noncomputable def includeBit (K : Type) [Field K] [CharP K 2] : Bit →+* LaurentSeries K :=
  (HahnSeries.C (Γ := ℤ)).comp (ZMod.castHom (dvd_refl 2) K)

theorem laurent_lifting {M : blocks A t → Matrix G G (LaurentSeries K)}
    (hM : Matches A t (includeBit K) M) (y : Test)
    (l : (G → LaurentSeries K) →ₗ[LaurentSeries K] LaurentSeries K) (v : G → LaurentSeries K)
    (c : K) (hc : l v = HahnSeries.C c) :
    Solves A t (includeBit K) y M (perturb l v c hc) ↔
      Solves A t (RingHom.id Bit) y (endpoint A t) id := by
  let _ : CharP (LaurentSeries K) 2 := laurent_two (K := K)
  exact descent A t _ _ hM (perturb l v c hc).surjective

theorem local_family_iff {P : Type} (b : P → HOne A →+ Bit) (y : P → Test)
    (hy : ∀ p, Reads A t (b p) (y p))
    {M : blocks A t → Matrix G G (LaurentSeries K)} (hM : Matches A t (includeBit K) M)
    (Z : (G → LaurentSeries K) ≃ₗ[LaurentSeries K] (G → LaurentSeries K)) :
    (∃ p, ∀ c, b p c = 0) ↔ ∃ p, Solves A t (includeBit K) (y p) M Z := by
  let _ : CharP (LaurentSeries K) 2 := laurent_two (K := K)
  exact exists_congr fun p => (solve_evaluation A t _ (hy p) hM Z.surjective).symm

end Qdp

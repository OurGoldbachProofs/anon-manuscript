import TwistCompatibility.Genus2.NonSplit.Invariants

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TwistCompatibility.Genus2.NonSplit
open Family Module
local notation "F" => ZMod 2

/-- Lengths include infinity for a quintic. They are
21111, 2211, 3111, 321, 411, 51, 222, 33, 42, 6. -/
def table : Fin 10 → Fin 6 → Fin 6 :=
  ![![1,0,2,3,4,5], ![1,0,3,2,4,5], ![1,2,0,3,4,5], ![1,2,0,4,3,5],
    ![1,2,3,0,4,5], ![1,2,3,4,0,5], ![1,0,3,2,5,4], ![1,2,0,4,5,3],
    ![1,2,3,0,5,4], ![1,2,3,4,5,0]]

def frob (k : Fin 10) : Perm :=
  Equiv.ofBijective (table k) (Finite.injective_iff_bijective.mp
    ((show ∀ j i t, table j i = table j t → i = t by decide +kernel) k))

def ranks : Fin 10 → ℕ := ![3,2,2,1,1,0,2,0,1,0]

abbrev Bits := F × F × F × F

def unpack : Bits ≃ V where
  toFun b := ![b.1,b.2.1,b.2.2.1,b.2.2.2]
  invFun x := (x 0,x 1,x 2,x 3)
  left_inv _ := rfl
  right_inv x := by ext i; fin_cases i <;> rfl

def test (k : Fin 10) (b : Bits) :=
  decide (∀ i, binary (unpack b) (table k i) = binary (unpack b) i)

theorem count_fixed (k : Fin 10) :
    Nat.card (fixedBy (frob k)) = 2 ^ ranks k := by
  have e : ↥(fixedBy (frob k)) ≃ {b // test k b = true} :=
    Equiv.subtypeEquiv unpack.symm fun x => by
      simp only [mem_fixed,test,Equiv.apply_symm_apply,decide_eq_true_eq]
      rfl
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact (show ∀ j, (Finset.univ.filter fun b => test j b = true).card =
    2 ^ ranks j by decide +kernel) k

theorem identity (v : V) : act 1 v = v := cut_canon _

def relabel (σ : Perm) : V ≃ₗ[F] V where
  toFun := act σ
  invFun := act σ⁻¹
  left_inv x := by rw [← compose,mul_inv_cancel,identity]
  right_inv x := by rw [← compose,inv_mul_cancel,identity]
  map_add' := map_add _
  map_smul' := map_smul _

def changeLabels (σ τ' u : Perm) (h : σ * u = u * τ') :
    ↥(fixedBy σ) ≃ ↥(fixedBy τ') :=
  Equiv.subtypeEquiv (relabel u).toEquiv fun x => by
    change x ∈ fixedBy σ ↔ act u x ∈ fixedBy τ'
    simp only [fixedBy,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,
      sub_eq_zero,← compose,← h]
    rw [compose]
    exact ((relabel u).injective.eq_iff).symm

/-- Extra inertia constraints can only decrease this dimension. -/
theorem dimension (k : Fin 10) {σ : Perm} (u : Perm) (h : σ * u = u * frob k) :
    finrank F (fixedBy σ) = ranks k := by
  have e := (Nat.card_congr (changeLabels _ _ _ h)).trans (count_fixed k)
  classical
  rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := F),ZMod.card] at e
  exact (pow_right_strictMono₀ (by decide : (1:ℕ) < 2)).injective e

theorem galois_bound {G : Type} (action : G → Perm) (g : G) (k : Fin 10)
    (u : Perm) (h : action g * u = u * frob k) :
    finrank F (invariants action) ≤ ranks k := by
  rw [← dimension k u h]
  exact Submodule.finrank_mono (iInf_le _ g)

end TwistCompatibility.Genus2.NonSplit

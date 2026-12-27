import KugaSatakeCliffordLifting.KscCayley

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace KugaSatakeCliffordLifting

open Quaternion
variable {K : Type*} [Field K]

abbrev Triples (K : Type*) [Field K] :=
  (Oct K ≃ₗ[K] Oct K) × (Oct K ≃ₗ[K] Oct K) × (Oct K ≃ₗ[K] Oct K)

def related (d : K) : Subgroup (Triples K) where
  carrier := {g | (∀ x, octNorm d (g.1 x) = octNorm d x) ∧
    (∀ y, octNorm d (g.2.1 y) = octNorm d y) ∧ (∀ z, octNorm d (g.2.2 z) = octNorm d z) ∧
    ∀ x y z, trilinear d (g.1 x) (g.2.1 y) (g.2.2 z) = trilinear d x y z}
  one_mem' := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨ha,hb,hc,ht⟩ ⟨ka,kb,kc,kt⟩
    exact ⟨fun x => (ha _).trans (ka x), fun y => (hb _).trans (kb y),
      fun z => (hc _).trans (kc z), fun x y z => (ht _ _ _).trans (kt x y z)⟩
  inv_mem' := by
    rintro a ⟨ha,hb,hc,ht⟩
    exact ⟨fun x => by simpa using (ha (a.1.symm x)).symm,
      fun y => by simpa using (hb (a.2.1.symm y)).symm,
      fun z => by simpa using (hc (a.2.2.symm z)).symm,
      fun x y z => by simpa using (ht (a.1.symm x) (a.2.1.symm y) (a.2.2.symm z)).symm⟩

variable {d : K}

def cycle (g : related d) : related d := by
  obtain ⟨⟨a,b,c⟩,ha,hb,hc,ht⟩ := g
  refine ⟨(b,c,a),hb,hc,ha,fun x y z => ?_⟩
  exact (cyclicReal d (a z) (b x) (c y)).symm.trans ((ht z x y).trans (cyclicReal d z x y))

def triality (d : K) : MulAut (related d) where
  toFun := cycle
  invFun g := cycle (cycle g)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem trialityCube (d : K) : triality d ^ 3 = 1 := by
  apply MulEquiv.ext
  intro g
  rfl

def centerSign (d : K) : related d :=
  ⟨(1, LinearEquiv.neg K, LinearEquiv.neg K), fun _ => rfl, normNeg d, normNeg d,
    trilinearNeg d⟩

theorem centralSign (g : related d) : g * centerSign d = centerSign d * g := by
  apply Subtype.ext
  apply Prod.ext
  · change g.val.1 * 1 = 1 * g.val.1
    rw [one_mul,mul_one]
  · apply Prod.ext <;> apply LinearEquiv.ext <;> intro x
    · exact map_neg g.val.2.1 x
    · exact map_neg g.val.2.2 x

variable [CharZero K]

theorem movedSign (d : K) : triality d (centerSign d) ≠ centerSign d := by
  intro e
  have u := congrArg (fun g : related d => (g.val.1 (1,0)).1.re) e
  change (-(1 : ℍ[K])).re = (1 : ℍ[K]).re at u
  norm_num at u

theorem trialityOuter (d : K) :
    ¬∃ g : related d, ∀ h, triality d h = g * h * g⁻¹ := by
  rintro ⟨g,hg⟩
  exact movedSign d (by rw [hg, centralSign, mul_inv_cancel_right])

theorem orderThree (d : K) : orderOf (triality d) = 3 := by
  apply orderOf_eq_prime (trialityCube d)
  intro e
  exact movedSign d (by rw [e]; rfl)

end KugaSatakeCliffordLifting

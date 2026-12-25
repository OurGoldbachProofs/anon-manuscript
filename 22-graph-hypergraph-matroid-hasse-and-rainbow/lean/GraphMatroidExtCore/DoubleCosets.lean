import GraphMatroidExtCore.NonAbelianRainbow
import Mathlib.Data.Fintype.Perm

namespace GraphMatroidExt
open MulAction Function

variable {G : Type*} [Group G] {H W : Subgroup G}
def symOrbit (φ : H →* W) (z : G) (h : H) : G := h.val * z * (φ h).val⁻¹

theorem symbolProjection (φ : H →* W) (z : G) (h : H) :
    (↑(symOrbit φ z h) : G ⧸ W) = h • (z : G ⧸ W) :=
  QuotientGroup.mk_mul_of_mem _ (W.inv_mem (φ h).property)

theorem orbitFree (φ : H →* W) (f : G → G)
    (law : ∀ (h : H) x, f (h.val*x) = f x * (φ h).val⁻¹)
    (ok : Bijective fun x => x * f x) (z : G) : Injective (symOrbit φ z) := by
  obtain ⟨x,rfl⟩ := ok.surjective z
  intro h k e
  apply Subtype.ext
  apply mul_right_cancel (b := x)
  apply ok.injective
  change h.val*x * f (h.val*x) = k.val*x * f (k.val*x)
  rw [law,law,mul_assoc,mul_assoc]
  simpa only [symOrbit,mul_assoc] using e

theorem uniformMultiplicity (φ : H →* W) (z : G) (free : Injective (symOrbit φ z))
    (a : G ⧸ W) (ha : a ∈ orbit H (z : G ⧸ W)) :
    Nat.card {y : G // y ∈ Set.range (symOrbit φ z) ∧ (y : G ⧸ W) = a} =
      Nat.card (stabilizer H (z : G ⧸ W)) := by
  obtain ⟨g,rfl⟩ := mem_orbit_iff.mp ha
  let F := {y : G // y ∈ Set.range (symOrbit φ z) ∧ (y : G ⧸ W) = g • (z : G ⧸ W)}
  let J := stabilizer H (z : G ⧸ W)
  let b : J → F := fun t => ⟨symOrbit φ z (g*t.val), ⟨_,rfl⟩, by
    rw [symbolProjection,mul_smul,mem_stabilizer_iff.mp t.property]⟩
  have he : Bijective b := by
    constructor
    · intro t u h
      exact Subtype.ext (mul_left_cancel (free (congrArg Subtype.val h)))
    · rintro ⟨_,⟨h,rfl⟩,e⟩
      rw [symbolProjection] at e
      have hs : g⁻¹*h ∈ J := by
        rw [mem_stabilizer_iff,mul_smul,inv_smul_eq_iff]
        exact e
      refine ⟨⟨_,hs⟩,Subtype.ext ?_⟩
      change symOrbit φ z (g*(g⁻¹*h)) = symOrbit φ z h
      rw [mul_inv_cancel_left]
  exact Nat.card_congr (Equiv.ofBijective b he).symm

theorem multiplicityIndex [Finite G] (z : G ⧸ W) :
    Nat.card (orbit H z) * Nat.card (stabilizer H z) = Nat.card H := by
  rw [Nat.card_congr (orbitEquivQuotientStabilizer H z)]
  exact (stabilizer H z).card_eq_card_quotient_mul_card_subgroup.symm

variable {C Y : Type*}
abbrev Routing (r : C → Y → C) := {y : C → Y // Bijective fun i => r i (y i)}

theorem taggedEq {P Q : Y → Prop} (p : P = Q) (x : Subtype P) (y : Subtype Q)
    (h : x.val = y.val) : HEq x y := by
  subst Q
  exact heq_of_eq (Subtype.ext h)

noncomputable def routeEquiv (r : C → Y → C) :
    Routing r ≃ Σ σ : Equiv.Perm C, ∀ i, {y : Y // r i y = σ i} where
  toFun v := ⟨Equiv.ofBijective _ v.property, fun i => ⟨v.val i,rfl⟩⟩
  invFun w := ⟨fun i => (w.2 i).val, by
    have e : (fun i => r i (w.2 i).val) = w.1 := funext fun i => (w.2 i).property
    rw [e]
    exact w.1.bijective⟩
  left_inv _ := rfl
  right_inv w := by
    apply Sigma.ext
    · exact Equiv.ext fun i => (w.2 i).property
    · exact Function.hfunext (by rfl) (fun i j he => by
        cases he
        apply taggedEq
        · change (fun y => r i y = r i (w.2 i).val) = (fun y => r i y = w.1 i)
          rw [(w.2 i).property]
        · rfl)

theorem blockMultiplicity [Fintype C] [Finite Y] (r : C → Y → C) (u : ℕ)
    (uniform : ∀ i j, Nat.card {y // r i y = j} = u) :
    Nat.card (Routing r) = (Fintype.card C).factorial * u ^ Fintype.card C := by
  classical
  rw [Nat.card_congr (routeEquiv r), Nat.card_sigma]
  simp only [Nat.card_pi, uniform, Finset.prod_const,Finset.card_univ,
    Finset.sum_const,smul_eq_mul,Fintype.card_perm]

theorem pinOneRow (t u : ℕ) :
    (t+1) * u * (t.factorial * u ^ t) = (t+1).factorial * u ^ (t+1) := by
  rw [Nat.factorial_succ,pow_succ]
  ring

end GraphMatroidExt

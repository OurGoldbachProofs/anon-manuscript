import K3HassePrincipleAndAllOrderFibrations.KhfEisenCharacter

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace K3HassePrincipleAndAllOrderFibrations
namespace Eisen

/-!
The order-three orbit calculation behind the supplementary law. A multiple of three
summed on every free orbit vanishes modulo nine.
-/

lemma threeOrbit {α : Type*} [Fintype α] (r : Equiv.Perm α) (d : α) (f : α → ℤ)
    (hr : ∀ x, r (r (r x)) = x) (hd : ∀ x, r x = x ↔ x = d)
    (hf : ∀ x, f (r x) = f x) (hm : ∀ x, 3 ∣ f x) : ∑ x, f x ≡ f d [ZMOD 9] := by
  classical
  let k (x : α) := (Fintype.equivFin α x).val
  have hi : Function.Injective k := Fin.val_injective.comp (Fintype.equivFin α).injective
  let g (x : α) := if k x < k (r x) ∧ k x < k (r (r x)) then f x else 0
  have h (x : α) : f x = g x + g (r x) + g (r (r x)) + if x = d then f d else 0 := by
    by_cases hx : x = d
    · subst x
      have hrd := (hd d).mpr rfl
      simp [g, hrd]
    have h₁ : k (r x) ≠ k x := fun he => hx ((hd x).mp (hi he))
    have h₂ : k (r (r x)) ≠ k (r x) := fun he => h₁ (congrArg k (r.injective (hi he)))
    have h₃ : k x ≠ k (r (r x)) := by
      intro he
      apply h₁
      exact (congrArg (fun z => k (r z)) (hi he)).trans (congrArg k (hr x))
    simp only [g, hr, hf, hx, ↓reduceIte]
    split_ifs <;> omega
  have hsum : ∑ x, f x = 3 * ∑ x, g x + f d := by
    calc
      _ = ∑ x, (g x + g (r x) + g (r (r x)) + if x = d then f d else 0) :=
        Finset.sum_congr rfl fun x _ => h x
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Equiv.sum_comp r g, Equiv.sum_comp r (fun x => g (r x)), Equiv.sum_comp r g]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
  have h3 : (3 : ℤ) ∣ ∑ x, g x := by
    apply Finset.dvd_sum
    intro i _
    unfold g
    split
    · exact hm _
    · exact dvd_zero _
  rw [hsum, Int.modEq_iff_dvd]
  omega

variable {p : ℕ} [Fact p.Prime]

def rotateTriple (p : ℕ) [Fact p.Prime] : Equiv.Perm (ZMod p × ZMod p) where
  toFun a := (a.2, 1 - a.1 - a.2)
  invFun a := (1 - a.1 - a.2, a.1)
  left_inv := by
    rintro ⟨x,y⟩
    exact Prod.ext (show 1 - y - (1 - x - y) = x by ring) rfl
  right_inv := by
    rintro ⟨x,y⟩
    exact Prod.ext rfl (show 1 - (1 - x - y) - x = y by ring)

lemma sumRotation (g : ZMod p → ZMod p → ZMod p → ℤ) :
    (∑ a : ZMod p × ZMod p, g a.2 (1 - a.1 - a.2) a.1) =
      ∑ a : ZMod p × ZMod p, g a.1 a.2 (1 - a.1 - a.2) := by
  have h := Equiv.sum_comp (rotateTriple p) (fun a => g a.1 a.2 (1 - a.1 - a.2))
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  rintro ⟨x,y⟩ _
  change g y (1 - x - y) x = g y (1 - x - y) (1 - y - (1 - x - y))
  rw [show 1 - y - (1 - x - y) = x by ring]

lemma rotateCube (a : ZMod p × ZMod p) :
    rotateTriple p (rotateTriple p (rotateTriple p a)) = a := by
  rcases a with ⟨x,y⟩
  ext <;> simp [rotateTriple]
  ring

lemma rotateFixed (hp : (3 : ZMod p) ≠ 0) (a : ZMod p × ZMod p) :
    rotateTriple p a = a ↔ a = (3⁻¹, 3⁻¹) := by
  rcases a with ⟨x,y⟩
  change (y, 1 - x - y) = (x,y) ↔ _
  rw [Prod.mk.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, he⟩
    have h : y = 3⁻¹ := by
      rw [← one_div, eq_div_iff hp]
      linear_combination -he
    exact ⟨h,h⟩
  · rintro ⟨rfl,rfl⟩
    refine ⟨rfl, ?_⟩
    field_simp
    ring

end Eisen
end K3HassePrincipleAndAllOrderFibrations

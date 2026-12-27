import TutteFlowBoundaryPotentialSystems.TfbRound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb

namespace Rounding

variable {V E : Type} [DecidableEq V] [Fintype E]

theorem root_eq {C : Type} [AddCommGroup C] [Fintype V] (a b : V → C) (r : V)
    (ha : ∑ v, a v = 0) (hb : ∑ v, b v = 0)
    (rest : ∀ v, v ≠ r → a v = b v) : a = b := by
  funext x
  by_cases hx : x = r
  · subst x
    have eq := Finset.sum_congr (s₁ := Finset.univ.erase r) (f := a) (g := b) rfl
      (fun v hv => rest v (Finset.mem_erase.mp hv).1)
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r),eq] at ha
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r)] at hb
    exact add_left_cancel (ha.trans hb.symm)
  exact rest x hx

theorem integer_root [Fintype V] (G : Network V E) (r : V) (x : E → ℝ)
    (u : {v // v ≠ r} → ℤ) (h : ∀ v : {v // v ≠ r}, boundary G x v = (u v : ℝ)) :
    ∃ y : V → ℤ, (∀ v, boundary G x v = (y v : ℝ)) ∧
      ∀ v : {v // v ≠ r}, y v = u v := by
  let z : V → ℤ := fun v => if hv : v ≠ r then u ⟨v,hv⟩ else 0
  let y := fun v => z v - point r (∑ i, z i) v
  have sy : ∑ v, y v = 0 := by simp [y, point, Finset.sum_sub_distrib]
  have rest (v : {v // v ≠ r}) : y v = u v := by
    simp [y, z, point, v.property, Ne.symm v.property]
  refine ⟨y, ?_, rest⟩
  have net := root_eq (boundary G x) (fun v => (y v : ℝ)) r (boundary_total G x)
    (by exact_mod_cast sy) (fun v hv => ?_)
  · exact congrFun net
  · have ueq : y v = u ⟨v,hv⟩ := rest ⟨v,hv⟩
    rw [ueq]
    exact h ⟨v,hv⟩

def ones (E : Type) : E → ℤ := fun _ => 1

theorem half_boundary (G : Network V E) (f : E → ℝ) (v : V) :
    boundary G (fun e => (1 - f e) / 2) v =
      (((boundary G (ones E) v : ℤ) : ℝ) - boundary G f v) / 2 := by
  rw [← difference_boundary G (ones E) f v, boundary_apply, boundary_apply, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  simp only [ones, Int.cast_one]
  split_ifs <;> ring

theorem orient_bits (G : Network V E) (g : E → ℤ) (bit : Bits g)
    (v : V) :
    boundary G (fun e => if g e = 1 then (-1 : ZMod 3) else 1) v =
      ((boundary G (ones E) v : ℤ) : ZMod 3) + ((boundary G g v : ℤ) : ZMod 3) := by
  let cast := (Int.castRingHom (ZMod 3)).toAddMonoidHom
  have same : (fun e => if g e = 1 then (-1 : ZMod 3) else 1) =
      (fun e => cast (ones E e)) + (fun e => cast (g e)) := by
    funext e
    rcases bit e with h | h <;> rw [Pi.add_apply,h] <;> simp only [ones] <;> decide
  rw [same, boundary_add, Pi.add_apply, boundary_map, boundary_map]
  rfl

/-- Choose the lattice coset simultaneously carrying parity and the desired
modular boundary. Divide the signed flow into reference-direction bits. -/
theorem orient_lift [Fintype V] (G : Network V E) (r : V)
    (lift : ∀ b : {v // v ≠ r} → ℤ, ∃ (f : E → ℝ) (z : {v // v ≠ r} → ℤ),
      (∀ e, |f e| ≤ 1 + 1 / ((Fintype.card E : ℝ) + 1)) ∧
      ∀ v : {v // v ≠ r}, boundary G f v = (b v : ℝ) + 6 * (z v : ℝ)) :
    GroupConnected G (ZMod 3) := by
  intro β bal
  let a := boundary G (ones E)
  let u := fun v : {v // v ≠ r} => ((β v - (a v : ZMod 3)).val : ℤ)
  let b := fun v : {v // v ≠ r} => a v - 2 * u v
  obtain ⟨f,z,hf,net⟩ := lift b
  let x := fun e => (1 - f e) / 2
  have hx (v : {v // v ≠ r}) : boundary G x v = ((u v - 3 * z v : ℤ) : ℝ) := by
    unfold x
    rw [half_boundary,net]
    unfold b a
    push_cast
    ring
  obtain ⟨y,hy,rest⟩ := integer_root G r x (fun v => u v - 3 * z v) hx
  let δ : ℝ := 1 / ((Fintype.card E : ℝ) + 1)
  have nonneg : 0 ≤ δ := by unfold δ; positivity
  have small : (Fintype.card E : ℝ) * δ < 1 := by
    unfold δ
    rw [← mul_div_assoc, mul_one, div_lt_iff₀ (by positivity)]
    linarith
  have bound (e) : -δ ≤ x e ∧ x e ≤ 1 + δ := by
    have he : |f e| ≤ 1 + δ := hf e
    obtain ⟨lo,hi⟩ := abs_le.mp he
    unfold x
    constructor <;> linarith
  obtain ⟨g,bit,bg⟩ := exact_bits G y x δ nonneg small bound hy
  refine ⟨fun e => if g e = 1 then -1 else 1, fun e => by dsimp only; split <;> decide, ?_⟩
  apply root_eq _ _ r (boundary_total _ _) bal
  intro v hv
  rw [orient_bits G g bit, bg, show y v = u ⟨v,hv⟩ - 3 * z ⟨v,hv⟩ from rest ⟨v,hv⟩]
  have three : (3 : ZMod 3) = 0 := by decide
  simp [u, a, three]

end Rounding

end Tfb

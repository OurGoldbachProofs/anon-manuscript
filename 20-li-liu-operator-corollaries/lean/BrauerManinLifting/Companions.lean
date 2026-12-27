import BrauerManinLifting.Affine
import BrauerManinLifting.Surface

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BrauerManinLifting
namespace Companions
open Charts Surface

/-- At each odd place for the everywhere-constant companion, we either
have a split algebra or use one of the two residue tests. -/
def oddW (m p : ℕ) (split : Prop) (e : ZMod 2) : Prop :=
  (split ∧ e = 0) ∨ (¬ split ∧ ∃ u v : ZMod p, (u ≠ 0 ∨ v ≠ 0) ∧
    (p ∣ m → u = 0 → test True (17*v^2) e) ∧
    (¬ p ∣ m ∨ u ≠ 0 →
      test (p ∣ m) (17*(m : ZMod p)*v^2-u^2) e ∧
      test (p ∣ m) (u^2+17*(m : ZMod p)*v^2) e))

theorem w_exact {p m : ℕ} [Fact p.Prime] (split : Prop)
    (gap : ¬split → ¬ p ∣ m → (34 : ZMod p) ≠ 0)
    (support : p ∣ m → p % 8 = 1 ∧ (17 : ZMod p) ≠ 0 ∧ IsSquare (17 : ZMod p))
    (e : ZMod 2) : oddW m p split e ↔ e = 0 := by
  constructor
  · rintro (⟨_,rfl⟩|⟨ns,u,v,pr,central,outer⟩)
    · rfl
    by_cases h : p ∣ m
    · by_cases z : u = 0
      · have nv := pr.resolve_left (not_not.mpr z)
        have g := (support h).2
        exact (central h z (mul_ne_zero g.1 (pow_ne_zero 2 nv))).mpr
          (fun _ => g.2.mul (IsSquare.sq v))
      have b := (outer (.inr z)).2
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr h,mul_zero,zero_mul,add_zero] at b
      exact (b (pow_ne_zero 2 z)).mpr (fun _ => IsSquare.sq u)
    obtain ⟨a,b⟩ := outer (.inl h)
    have g : 17*(m : ZMod p)+17*m ≠ 0 := by
      rw [show 17*(m : ZMod p)+17*m = 34*m by ring]
      exact mul_ne_zero (gap ns h) (mt (ZMod.natCast_eq_zero_iff m p).mp h)
    exact good _ _ u v e g pr (fun ne => (a ne).mpr fun t => (h t).elim)
      (fun ne => (b ne).mpr fun t => (h t).elim)
  rintro rfl
  by_cases s : split
  · exact .inl ⟨s,rfl⟩
  refine .inr ⟨s,1,0,.inl one_ne_zero,fun _ z => (one_ne_zero z).elim,fun _ => ?_⟩
  simpa [test] using (show p ∣ m → IsSquare (-1 : ZMod p) from
    fun h => (prime_square (support h).1).1)

theorem at_two {m : ℕ} (h : (m : ZMod 8) = 1) (e : ZMod 2) :
    (∃ u v : ZMod 8, primitive u v ∧ allows (17*(m : ZMod 8)*v^2-u^2) e ∧
      allows (u^2+17*(m : ZMod 8)*v^2) e) ↔ e = 0 := by
  constructor
  · rintro ⟨u,v,pr,a,b⟩
    exact constant_two _ _ _ _ h pr a b
  rintro rfl
  refine ⟨0,1,by simp [primitive],?_⟩
  rw [h]
  unfold allows
  decide

theorem u_both :
    ∀ e : ZMod 2, ∃ u : ZMod 8, allows (2-u^2) e ∧ allows (u^2+2) e := by
  unfold allows
  decide

theorem obstruction_removed {I : Type} [Fintype I] (S : I → Set (ZMod 2)) (w : I)
    (live : ∀ i, (S i).Nonempty)
    (rule : ∀ e : ZMod 2, ∀ u : ZMod 8, allows (2-u^2) e → allows (u^2+2) e → e ∈ S w) :
    ∃ x : I → ZMod 2, (∀ i, x i ∈ S i) ∧ ∑ i, x i = 0 := by
  apply Affine.single S w _ live
  apply Set.eq_univ_of_forall
  intro e
  obtain ⟨u,a,b⟩ := u_both e
  exact rule e u a b

/-- Choose an actual point off the branch divisor on each of the
two covers. Only the geometric point estimates are inputs. -/
theorem cover {I : Type} [Fintype I] (S : I → Set (ZMod 2)) (w : I)
    (live : ∀ i, (S i).Nonempty) (p : ℕ) (hp : 23 ≤ p)
    (Y : ZMod 2 → Finset ℕ) (discard : ZMod 2 → Finset ℕ)
    (bound : ∀ e, (discard e).card ≤ 12)
    (weil : ∀ e, (p:ℝ)+1-2*Real.sqrt p ≤ (Y e).card)
    (unit : ∀ e, ∀ x ∈ Y e, x ∉ discard e → e ∈ S w) :
    ∃ x : I → ZMod 2, (∀ i, x i ∈ S i) ∧ ∑ i, x i = 0 := by
  apply Affine.single S w _ live
  apply Set.eq_univ_of_forall
  intro e
  have lt := both_signs p hp (fun c => (Y c).card) (fun c => (discard c).card) bound weil e
  have n : ¬ Y e ⊆ discard e := fun h => (not_le.mpr lt) (Finset.card_le_card h)
  obtain ⟨x,mem,out⟩ := Finset.not_subset.mp n
  exact unit e x mem out

end Companions

end BrauerManinLifting

module
public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdt

/- The labels can live in any group of quadratic characters. -/
variable {I A : Type} [AddCommGroup A]

def missed (a b : I → A) : Prop :=
  ∀ i j, a i ≠ a j → b i = b j ∨ b i - b j = a i - a j

theorem triangle {a b : I → A} (h : missed a b) {i j k : I}
    (hij : a i ≠ a j) (hik : a i ≠ a k) (hjk : a j ≠ a k)
    (hb : b i = b j) : b i = b k := by
  rcases h i k hik with p | p
  · exact p
  rcases h j k hjk with q | q
  · exact hb.trans q
  rw [← hb, p] at q
  exact False.elim (hij (sub_left_inj.mp q))

theorem all_same {a b : I → A} (h : missed a b) {i j k : I}
    (hij : a i ≠ a j) (hik : a i ≠ a k) (hjk : a j ≠ a k)
    (hb : b i = b j) (x : I) : b x = b i := by
  have hc := triangle h hij hik hjk hb
  by_cases hxi : a x = a i
  · have hj : a j ≠ a x := hxi.symm ▸ hij.symm
    have hk : a k ≠ a x := hxi.symm ▸ hik.symm
    exact (triangle h hjk hj hk (hb.symm.trans hc)).symm.trans hb.symm
  by_cases hxj : a x = a j
  · have hk : a k ≠ a x := hxj.symm ▸ hjk.symm
    exact (triangle h hik (Ne.symm hxi) hk hc).symm
  exact (triangle h hij (Ne.symm hxi) (Ne.symm hxj) hb).symm

theorem swap_missed {a b : I → A} (h : missed a b) : missed a (a - b) := by
  intro i j ne
  simp only [Pi.sub_apply]
  rcases h i j ne with h₁ | h₂
  · exact Or.inr (by rw [h₁]; abel)
  · left
    rw [sub_eq_sub_iff_add_eq_add] at h₂ ⊢
    rw [← h₂, add_comm]

theorem constant_zero [Module (ZMod 2) A] (a : Fin 5 → A)
    (s : ∑ x, a x = 0) (i : Fin 5) (h : ∀ x, a x = a i) : a = 0 := by
  have hc : ∑ _ : Fin 5, a i = (5 : ZMod 2) • a i := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simpa using (Nat.cast_smul_eq_nsmul (ZMod 2) 5 (a i)).symm
  have ee : ∑ x, a x = ∑ _ : Fin 5, a i := Finset.sum_congr rfl (fun x _ => h x)
  rw [s, hc, show (5 : ZMod 2) = 1 by decide, one_smul] at ee
  exact funext fun x => (h x).trans ee.symm

/-- We can test every omitted mark, so three different labels suffice. -/
theorem separating_pair [Module (ZMod 2) A] (a b : Fin 5 → A)
    (sa : ∑ x, a x = 0) (sb : ∑ x, b x = 0)
    (i j k : Fin 5) (hij : a i ≠ a j) (hik : a i ≠ a k) (hjk : a j ≠ a k)
    (hb : b ≠ 0) (hne : b ≠ a) :
    ∃ u v, a u ≠ a v ∧ b u ≠ b v ∧ b u - b v ≠ a u - a v := by
  by_contra no
  have h : missed a b := by
    intro u v huv
    by_cases e : b u = b v
    · exact Or.inl e
    exact Or.inr (by_contra fun d => no ⟨u,v,huv,e,d⟩)
  rcases h i j hij with h₁ | h₂
  · exact hb (constant_zero b sb i (all_same h hij hik hjk h₁))
  · have e : (a-b) i = (a-b) j := by
      simp only [Pi.sub_apply]
      rw [sub_eq_sub_iff_add_eq_add] at h₂ ⊢
      rw [← h₂, add_comm]
    have sz : ∑ x, (a-b) x = 0 := by simp [Finset.sum_sub_distrib, sa, sb]
    exact hne (sub_eq_zero.mp (constant_zero (a-b) sz i
      (all_same (swap_missed h) hij hik hjk e))).symm

theorem odd_remaining {a b : I → A} (v : A →+ ZMod 2) {i j : I}
    (h : a i ≠ a j) (ha : v (a i) = 0) (ha' : v (a j) = 0)
    (hb : v (b i) = 1) (hb' : v (b j) = 0) :
    a i ≠ a j ∧ b i ≠ b j ∧ b i - b j ≠ a i - a j := by
  refine ⟨h, ?_, ?_⟩
  · intro e
    exact one_ne_zero (hb.symm.trans ((congrArg v e).trans hb'))
  · intro e
    have := congrArg v e
    simp [ha, ha', hb, hb'] at this

end Qdt

module
public import DualSmaleMeanValue.DsmPolar
public import DualSmaleMeanValue.DsmSecant

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
open Polynomial Complex
open scoped ComplexConjugate
namespace DualSmaleMeanValue

def lin (A B : ℂ[X]) (z : ℂ) := A + C z * B

def times (L : ℂ[X] →ₗ[ℂ] ℂ) (A : ℂ[X]) := L.comp (LinearMap.mulLeft ℂ A)

lemma times_apply (L : ℂ[X] →ₗ[ℂ] ℂ) (A p : ℂ[X]) : times L A p = L (A*p) := rfl

lemma lin_apply (L : ℂ[X] →ₗ[ℂ] ℂ) (A B p : ℂ[X]) (z : ℂ) :
    L (lin A B z * p) = L (A*p) + z * L (B*p) := by
  rw [lin, add_mul, mul_assoc, ← smul_eq_C_mul, map_add, map_smul, smul_eq_mul]

/-- The diagonal and its first variation, including degree drop. -/
lemma diagonal (A B : ℂ[X]) (n : ℕ) (L : ℂ[X] →ₗ[ℂ] ℂ) :
    ∃ p : ℂ[X], p.natDegree ≤ n ∧ (∀ z, p.eval z = L (lin A B z ^ n)) ∧
      ∀ z, p.derivative.eval z = (n:ℂ) * L (B * lin A B z ^ (n-1)) := by
  induction n generalizing L with
  | zero => exact ⟨C (L 1), by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨p,hp,ep,dp⟩ := ih (times L A)
    obtain ⟨q,hq,eq,dq⟩ := ih (times L B)
    refine ⟨p + X*q, natDegree_add_le_of_degree_le (by omega)
      (natDegree_mul_le.trans (by rw [natDegree_X]; omega)), ?_, ?_⟩
    · intro z
      rw [eval_add, eval_mul, eval_X, ep, eq, pow_succ', lin_apply, times_apply, times_apply]
    intro z
    rw [map_add, derivative_mul, derivative_X, one_mul, eval_add, eval_add, eval_mul,
      eval_X, dp, eq, dq, times_apply, times_apply, times_apply, Nat.add_sub_cancel,
      Nat.cast_succ]
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.add_sub_cancel, pow_succ' (lin A B z) n,
        mul_left_comm B (lin A B z), lin_apply]
      ring

theorem grace_disk (A B : ℂ[X]) (s : Multiset ℂ) (hs : ∀ w ∈ s, ‖w‖ ≤ 1)
    (L : ℂ[X] →ₗ[ℂ] ℂ) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ L (lin A B z ^ s.card) = L (s.map (lin A B)).prod := by
  induction s using Multiset.induction_on generalizing L with
  | empty => exact ⟨0, by simp, by simp⟩
  | @cons w s ih =>
    obtain ⟨z,hz,ez⟩ := ih (fun x hx => hs _ (Multiset.mem_cons_of_mem hx)) (times L (lin A B w))
    rw [times_apply, times_apply] at ez
    let n := s.card + 1
    have hn : 0 < n := Nat.succ_pos _
    obtain ⟨p,hp,ep,dp⟩ := diagonal A B n L
    let v := L (lin A B w * (s.map (lin A B)).prod)
    let q := p - C v
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons]
    suffices ∃ x : ℂ, ‖x‖ ≤ 1 ∧ q.eval x = 0 by
      obtain ⟨x,hx,e⟩ := this
      rw [show q = p - C v from rfl, eval_sub, eval_C, ep] at e
      exact ⟨x,hx,sub_eq_zero.mp e⟩
    by_contra! he
    have hnz : ∀ r : ℂ, q.eval r = 0 → 1 < ‖r‖ :=
      fun r hr => lt_of_not_ge fun h => he r h hr
    have ht : (n:ℂ) * q.eval z + (w-z) * q.derivative.eval z = 0 := by
      dsimp only [q,v]
      rw [eval_sub, eval_C, map_sub, derivative_C, sub_zero, dp, ep, ← ez,
        show n - 1 = s.card by rfl, show lin A B z ^ n = lin A B z * lin A B z ^ s.card
          from pow_succ' _ _, lin_apply, lin_apply]
      ring
    have hq : q.natDegree ≤ n := by simpa [q, natDegree_sub_C] using hp
    obtain ⟨hc,hr⟩ := polar_obstruction hq hn hz (hs w (Multiset.mem_cons_self _ _))
      (fun a ha => (hnz _ ha).le) ht (he _ hz)
    obtain ⟨r, h⟩ := Multiset.card_pos_iff_exists_mem.mp (hc.symm ▸ hn : 0 < q.roots.card)
    have qn : q ≠ 0 := by intro e; simp [e] at h
    exact (hnz r ((mem_roots qn).mp h)).not_ge (hr r h)

/-- A simple, sole admissible diagonal root forces equality in every coordinate. -/
theorem grace_unique (A B : ℂ[X]) (s : Multiset ℂ) (hs : ∀ w ∈ s, ‖w‖ ≤ 1)
    (L : ℂ[X] →ₗ[ℂ] ℂ) (v : ℂ) (hv : L (s.map (lin A B)).prod = v)
    (hu : ∀ z : ℂ, ‖z‖ ≤ 1 → L (lin A B z ^ s.card) = v → z = 1)
    (hd : L (B * lin A B 1 ^ (s.card-1)) ≠ 0) : ∀ w ∈ s, w = 1 := by
  intro w hw
  obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem hw
  rw [Multiset.map_cons, Multiset.prod_cons] at hv
  rw [Multiset.card_cons] at hu hd
  cases ht : t.card with
  | zero =>
    have et := Multiset.card_eq_zero.mp ht
    subst t
    exact hu w (hs w hw) (by simpa using hv)
  | succ m =>
    by_contra hne
    obtain ⟨z,hz,ez⟩ := grace_disk A B t (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
      (times L (lin A B w))
    rw [times_apply, times_apply, hv] at ez
    let n := t.card + 1
    obtain ⟨p,hp,ep,dp⟩ := diagonal A B n L
    let q := p - C v
    have hq : q.natDegree ≤ n := by simpa [q, natDegree_sub_C] using hp
    have key (r : ℂ) (hr : q.eval r = 0) (hr' : ‖r‖ ≤ 1) : r = 1 := by
      apply hu r hr'
      rw [show q = p - C v from rfl, eval_sub, eval_C, ep] at hr
      exact sub_eq_zero.mp hr
    have ht' : (n:ℂ) * q.eval z + (w-z) * q.derivative.eval z = 0 := by
      dsimp only [q]
      rw [eval_sub, eval_C, map_sub, derivative_C, sub_zero, dp, ep, ← ez,
        show n - 1 = t.card by rfl, show lin A B z ^ n = lin A B z * lin A B z ^ t.card
          from pow_succ' _ _, lin_apply, lin_apply]
      ring
    have d1 : q.derivative.eval 1 ≠ 0 := by
      dsimp only [q]
      rw [map_sub, derivative_C, sub_zero, dp]
      exact mul_ne_zero (by exact_mod_cast (Nat.succ_ne_zero t.card)) hd
    by_cases e : q.eval z = 0
    · rw [e, mul_zero, zero_add, key _ e hz] at ht'
      exact mul_ne_zero (sub_ne_zero.mpr hne) d1 ht'
    have qn : q ≠ 0 := by intro h; simp [h] at e
    obtain ⟨hc,hr⟩ := polar_obstruction hq (Nat.succ_pos _) hz (hs w hw)
      (fun r h => le_of_not_gt fun hlt => by
        have eq := key r h hlt.le
        simp [eq] at hlt) ht' e
    have e' := (IsAlgClosed.splits q).eq_prod_roots
    have em : q.roots.map (fun x => X - C x) =
        q.roots.map (Function.const ℂ (X-1)) := by
      apply Multiset.map_congr rfl
      intro x hx
      simp [key _ ((mem_roots qn).mp hx) (hr x hx)]
    rw [em, Multiset.map_const, Multiset.prod_replicate, hc] at e'
    have pos : n-1 ≠ 0 := by dsimp [n]; omega
    apply d1
    rw [e', derivative_C_mul, derivative_pow]
    simp [zero_pow pos]

#print axioms times_apply
#print axioms lin_apply
#print axioms diagonal
#print axioms grace_disk
#print axioms grace_unique

end DualSmaleMeanValue

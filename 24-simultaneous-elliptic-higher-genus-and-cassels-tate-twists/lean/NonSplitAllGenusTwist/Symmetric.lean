import NonSplitAllGenusTwist.Alternating

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NonSplitAllGenusTwist.Permutation
open Equiv Finset
variable {α : Type} [DecidableEq α]
section

lemma transport (s : Perm α) (a b : α) :
    s * swap a b = swap (s a) (s b) * s := by
  ext i
  simp [Perm.mul_apply,swap_apply_def,apply_ite s]

/-- Three factorization certificates interpreted by the Frobenius action.
The second element cycles all letters except its fixed letter. -/
theorem symmetric [Finite α] (H : Subgroup (Perm α)) (s t : Perm α)
    (hs : s ∈ H) (ht : t ∈ H)
    (trans : ∀ x y, ∃ n : ℕ, (s^n) x = y) (i : α) (fix : t i = i)
    (long : ∀ x y, x ≠ i → y ≠ i → ∃ n : ℕ, (t^n) x = y)
    (a b : α) (ne : a ≠ b) (h : swap a b ∈ H) : H = ⊤ := by
  have pair (x y : α) (hxy : x ≠ y) : ∃ u ∈ H, u a = x ∧ u b = y := by
    obtain ⟨l,hl⟩ := trans a i
    obtain ⟨m,hm⟩ := trans i x
    have h₁ : (s^l) b ≠ i := fun e => ne ((s^l).injective (hl.trans e.symm))
    have h₂ : (s^m)⁻¹ y ≠ i := by
      intro e
      apply hxy
      rw [← hm,← e]
      exact (s^m).apply_symm_apply y
    obtain ⟨n,hn⟩ := long _ _ h₁ h₂
    have hfix : (t^n) i = i := by
      clear hn
      induction n with
      | zero => rfl
      | succ k ih => rw [pow_succ,Perm.mul_apply,fix]; exact ih
    refine ⟨s^m * t^n * s^l,H.mul_mem (H.mul_mem (H.pow_mem hs _) (H.pow_mem ht _))
      (H.pow_mem hs _), ?_, ?_⟩
    · simp only [Perm.mul_apply, hl, hfix, hm]
    simp only [Perm.mul_apply, hn]
    exact (s^m).apply_symm_apply y
  apply top_unique
  rw [← Perm.closure_isSwap]
  rw [Subgroup.closure_le]
  rintro _ ⟨x,y,hxy,rfl⟩
  obtain ⟨u,hu,hx,hy⟩ := pair x y hxy
  have he := H.mul_mem (H.mul_mem hu h) (H.inv_mem hu)
  rwa [transport,hx,hy,mul_inv_cancel_right] at he

end
variable {α : Type}
/- Right cocycles on the even subspace of the odd permutation module. -/
variable (z : Perm α → α → F)
    (cross : ∀ s t : Perm α, ∀ i, z (s*t) i = z s (t i) + z t i)


include cross in
lemma identity (i : α) : z 1 i = 0 := by
  have h := cross 1 1 i
  rw [one_mul,Perm.one_apply] at h
  exact add_eq_right.mp h.symm
variable [DecidableEq α]

include cross in
lemma endpoints (a b : α) : z (swap a b) a = z (swap a b) b := by
  have h := cross (swap a b) (swap a b) b
  have e : swap a b * swap a b = 1 := by
    simpa only [swap_inv] using inv_mul_cancel (swap a b)
  rw [e,identity z cross,swap_apply_right] at h
  exact CharTwo.add_eq_zero.mp h.symm

variable [Fintype α] (aug : ∀ s, ∑ i, z s i = 0)

include cross aug in
lemma off_pair (odd : Odd (Fintype.card α)) (a b i : α) (hab : a ≠ b)
    (hia : i ≠ a) (hib : i ≠ b) : z (swap a b) i = 0 := by
  have same (j : α) (ha : j ≠ a) (hb : j ≠ b) :
      z (swap a b) j = z (swap a b) i := by
    have ht := transport (swap i j) a b
    rw [swap_apply_of_ne_of_ne (Ne.symm hia) (Ne.symm ha),
      swap_apply_of_ne_of_ne (Ne.symm hib) (Ne.symm hb)] at ht
    have e := congrArg (fun s => z s i) ht
    simp only [cross,swap_apply_of_ne_of_ne hia hib,swap_apply_left] at e
    exact add_left_cancel ((add_comm _ _).trans e.symm)
  let u := z (swap a b) i
  let d := z (swap a b) a + u
  have form (j : α) : z (swap a b) j = u + (if j = a then d else 0) +
      (if j = b then d else 0) := by
    by_cases ha : j = a
    · subst j
      simp [d,hab,add_comm u,add_assoc,CharTwo.add_self_eq_zero]
    by_cases hb : j = b
    · subst j
      rw [← endpoints z cross]
      simp [d,ha,add_comm u,add_assoc,CharTwo.add_self_eq_zero]
    simp [ha,hb,same j ha hb,u]
  have h := aug (swap a b)
  have hcard : (Fintype.card α : F) = 1 := by
    obtain ⟨m,hm⟩ := odd
    rw [hm]
    push_cast
    rw [show (2:F) = 0 by decide,zero_mul,zero_add]
  simp_rw [form] at h
  simpa [sum_add_distrib,hcard,add_assoc,CharTwo.add_self_eq_zero] using h

include cross aug in
theorem vanishing (odd : Odd (Fintype.card α)) (o : α) :
    ∃ v : α → F, (∑ i, v i) = 0 ∧ ∀ s : Perm α, ∀ i, z s i = v (s i) + v i := by
  let u := fun i => z (swap o i) i
  have edge (a b : α) (hn : a ≠ b) : z (swap a b) a = u b + u a := by
    by_cases ha : o = a
    · subst a
      simp [u,show z (Equiv.refl α) o = 0 from identity z cross o,endpoints z cross o b]
    by_cases hb : o = b
    · subst b
      simp [u,show z (Equiv.refl α) o = 0 from identity z cross o,swap_comm a o]
    have ht := transport (swap o b) o a
    rw [swap_apply_left,swap_apply_of_ne_of_ne (Ne.symm ha) hn,swap_comm b a] at ht
    have e := congrArg (fun s => z s a) ht
    simp only [cross,swap_apply_right,swap_apply_of_ne_of_ne (Ne.symm ha) hn,
      off_pair z cross aug odd o b a hb (Ne.symm ha) hn,add_zero] at e
    rw [← e,endpoints z cross o b]
  have generator (s : Perm α) (hs : s.IsSwap) (i : α) : z s i = u (s i) + u i := by
    obtain ⟨a,b,hn,rfl⟩ := hs
    by_cases ha : i = a
    · rw [ha,swap_apply_left,edge _ _ hn]
    by_cases hb : i = b
    · rw [hb,swap_apply_right,← endpoints z cross,edge _ _ hn,add_comm]
    rw [off_pair z cross aug odd a b i hn ha hb,swap_apply_of_ne_of_ne ha hb,
      CharTwo.add_self_eq_zero]
  have all (s : Perm α) : ∀ i, z s i = u (s i) + u i := by
    have hs : s ∈ Submonoid.closure {p : Perm α | p.IsSwap} := by
      rw [Perm.mclosure_isSwap]; trivial
    induction hs using Submonoid.closure_induction with
    | mem s h => exact generator s h
    | one => intro i; simp [identity z cross,CharTwo.add_self_eq_zero]
    | mul x y _ _ hx hy =>
      intro i
      rw [cross,hx,hy,Perm.mul_apply,add_assoc,← add_assoc (u (y i)),
        CharTwo.add_self_eq_zero,zero_add]
  refine ⟨fun i => u i + ∑ j, u j, ?_, ?_⟩
  · obtain ⟨m,hm⟩ := odd
    simp [sum_add_distrib,hm,show (2:F) = 0 by decide,CharTwo.add_self_eq_zero]
  intro s i
  rw [all,add_add_add_comm (u (s i)),CharTwo.add_self_eq_zero,add_zero]
end NonSplitAllGenusTwist.Permutation

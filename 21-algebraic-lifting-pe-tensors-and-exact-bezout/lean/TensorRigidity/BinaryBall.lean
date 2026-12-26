import TensorRigidity.BinaryCount

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace TensorRigidity.Binary
open Equiv Finset Minor
open scoped Classical Pointwise

variable {G J m α E : Type} [Group G] [MulAction G (Option J)]
  [MulAction.IsPretransitive G (Option J)] [Fintype J] [DecidableEq J]
  [Fintype m] [DecidableEq m] [Fintype α] {r : ℕ}

theorem diagonal_drop (hG : IsPGroup 2 G) (j : J)
    (y : α → E → ZMod 2) (T : E → (Option J → α) → ZMod 2)
    (hT : ∀ t, Invariant G (T t))
    (hd : ∀ t i, T t (fun _ => i) = y i t)
    (ha : ∀ w, (fun t => T t w) ∈ stage y)
    (hr : ∀ t, (flat (T t)).rank < Fintype.card m) (b : m → α) :
    (∏ i, y (b i)) ∈ stage y ^ (Fintype.card m - 1) := by
  let _ := action G J m
  let A := J → Perm m
  let S := univ.filter (fun a : A => ∀ g : G, g • a = a)
  let v := fun (a : A) (i : m) (t : E) => entry (T t) b a i
  let f := fun a => ∏ i, v a i
  have h0 : ∑ a ∈ S, f a = 0 := by
    funext t
    simp only [f, v, Finset.sum_apply, Finset.prod_apply, Pi.zero_apply]
    have hinv (g : G) (a : A) :
        ∏ i, entry (T t) b (g • a) i = ∏ i, entry (T t) b a i := by
      symm
      exact Fintype.prod_equiv (col a (g⁻¹ • none)) _ _
        (fun i => (shift_entry g (hT t) b a i).symm)
    exact (orbit_sum hG _ hinv).symm.trans (array_zero j (hT t) (hr t) b)
  have h1 : (1 : A) ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _, fun g => ?_⟩
    change shift g (1 : J → Perm m) = 1
    have he (k : Option J) : col (1 : J → Perm m) k = 1 := by cases k <;> rfl
    funext k
    rw [shift, he, he, inv_one, mul_one]
    rfl
  have hd' : (∏ i, y (b i)) = f 1 := by
    refine prod_congr rfl fun i _ => ?_
    funext t
    have he (k : Option J) : col (1 : J → Perm m) k = 1 := by cases k <;> rfl
    simp only [v, entry, he, Perm.one_apply, hd]
  rw [← add_sum_erase _ _ h1] at h0
  rw [hd', eq_neg_of_add_eq_zero_left h0]
  apply Submodule.neg_mem
  apply Submodule.sum_mem
  intro a h
  obtain ⟨hne,hs⟩ := mem_erase.mp h
  obtain ⟨u,w,hu,hw⟩ := fixed_repeat (α := α) G a (mem_filter.mp hs).2 hne
  exact erase_degree y (v a) (fun _ => ha _) u
    (Or.inr ⟨w,hu,funext fun t => hw (T t) (hT t) b⟩)

theorem stabilize (hG : IsPGroup 2 G) (j : J)
    (y : α → E → ZMod 2) (T : E → (Option J → α) → ZMod 2)
    (hT : ∀ t, Invariant G (T t))
    (hd : ∀ t i, T t (fun _ => i) = y i t)
    (ha : ∀ w, (fun t => T t w) ∈ stage y)
    (hr : ∀ t, (flat (T t)).rank ≤ r) :
    stage y ^ (r+1) ≤ stage y ^ r := by
  conv_lhs => rw [stage, Submodule.span_pow]
  apply Submodule.span_le.mpr
  intro x hx
  obtain ⟨v,hv,rfl⟩ := Set.mem_pow_iff_prod.mp hx
  change (∏ i, v i) ∈ stage y ^ r
  by_cases h : ∃ i, v i = 1
  · obtain ⟨i,hi⟩ := h
    simpa only [Fintype.card_fin, Nat.add_sub_cancel] using
      erase_degree y v (fun k => Submodule.subset_span (hv k)) i (Or.inl hi)
  have ex (i) : ∃ k, y k = v i := by
    obtain ⟨a,e⟩ := hv i
    cases a with
    | none => exact False.elim (h ⟨i,e.symm⟩)
    | some k => exact ⟨k,e⟩
  choose b hb using ex
  have e := diagonal_drop hG j y T hT hd ha (m := Fin (r+1))
    (fun t => by rw [Fintype.card_fin]; exact Nat.lt_succ_of_le (hr t)) b
  simpa only [hb, Fintype.card_fin, Nat.add_sub_cancel] using e

/-- The exact binary list bound. Every tensor coefficient is affine in the
parameters. The constant tensor need not vanish. -/
theorem affine_ball (hG : IsPGroup 2 G) (j : J)
    (U : (α → ZMod 2) →ₗ[ZMod 2] ((Option J → α) → ZMod 2))
    (B : (Option J → α) → ZMod 2)
    (hT : ∀ t, Invariant G (U t + B))
    (hd : ∀ t i, (U t + B) (fun _ => i) = t i) (r : ℕ) :
    Nat.card {t // (flat (U t + B)).rank ≤ r} ≤
      ∑ k ∈ range (r+1), (Fintype.card α).choose k := by
  let X := {t // (flat (U t + B)).rank ≤ r}
  let y := fun i (t : X) => t.val i
  let T := fun t : X => U t.val + B
  have ha (w) : (fun t => T t w) ∈ stage y := by
    have eq : (fun t => T t w) =
        (∑ i, U (Pi.single i 1) w • y i) + B w • (1 : X → ZMod 2) := by
      funext t
      have hr : ∑ i, t.val i • (Pi.single i 1 : α → ZMod 2) = t.val := by
        ext a
        simp [Pi.single_apply]
      have he := congrArg (fun z => U z w) hr
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at he
      simp only [T, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, y,
        Pi.one_apply, mul_one]
      rw [← he]
      exact congrArg (· + B w) (sum_congr rfl fun i _ => mul_comm _ _)
    rw [eq]
    exact Submodule.add_mem _ (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (coord_stage y i)) (Submodule.smul_mem _ _ (one_stage y))
  rw [Nat.card_eq_fintype_card]
  exact binary_card y (fun _ _ h => Subtype.ext h)
    (stabilize hG j y T (fun _ => hT _) (fun _ => hd _) ha (fun t => t.property))

end TensorRigidity.Binary

module

public import SymmetricTableauxAndCodingBounds.CodPacking

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace SymmetricTableauxAndCodingBounds.Coding

open Finset

variable {ι K : Type*} [Fintype ι] [Field K] [Fintype K] [DecidableEq K]
  {D : Submodule K (ι → K)} {d : ℕ}

lemma linear_separated :
    Separated (words D) d ↔ ∀ x ∈ D, x ≠ 0 → d ≤ hammingNorm x := by
  constructor
  · intro h x hx hn
    exact h x (mem_words.mpr hx) 0 (mem_words.mpr D.zero_mem) hn
  · intro h x hx y hy ne
    rw [hammingDist_eq_hammingNorm]
    exact h _ (D.add_mem (D.neg_mem (mem_words.mp hx)) (mem_words.mp hy))
      (mt neg_add_eq_zero.mp ne)

lemma linear_extend (sep : Separated (words D) d) {z : ι → K}
    (h : ∀ x ∈ D, d ≤ hammingDist x z) :
    Separated (words (D ⊔ Submodule.span K {z})) d := by
  apply linear_separated.mpr
  intro x hx ne
  obtain ⟨y,hy,w,hw,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw
  by_cases ha : a = 0
  · simp only [ha, zero_smul, add_zero] at ne ⊢
    exact linear_separated.mp sep y hy ne
  · have hz := h _ (D.neg_mem (D.smul_mem a⁻¹ hy))
    rw [hammingDist_eq_hammingNorm, neg_neg, ← inv_smul_smul₀ ha z, ← smul_add] at hz
    exact hz.trans hammingNorm_smul_le_hammingNorm

/-- A maximal linear code covers with balls of radius d minus one. -/
theorem linear_gilbert_varshamov (ι K : Type*) [Fintype ι] [DecidableEq ι]
    [Field K] [Fintype K] [DecidableEq K] (d : ℕ) :
    ∃ D : Submodule K (ι → K), Separated (words D) d ∧
      Fintype.card K ^ Fintype.card ι ≤
        (words D).card * volume (Fintype.card ι) (Fintype.card K) (d - 1) := by
  classical
  let : Fintype (Submodule K (ι → K)) := Fintype.ofInjective words (by
    intro A B h
    ext x
    rw [← mem_words, ← mem_words (C := B), h])
  let S := univ.filter (fun E : Submodule K (ι → K) => Separated (words E) d)
  have he : (⊥ : Submodule K (ι → K)) ∈ S :=
    mem_filter.mpr ⟨mem_univ _, linear_separated.mpr (by simp)⟩
  obtain ⟨E,hE,hm⟩ := S.exists_max_image (fun F => Module.finrank K F) ⟨⊥, he⟩
  have sep := (mem_filter.mp hE).2
  refine ⟨E, sep, covering_bound (words E) (d - 1) ?_⟩
  intro z
  by_contra! h
  have hn : z ∉ E := fun hz => by simpa using h z (mem_words.mpr hz)
  have hi : E ⊔ Submodule.span K {z} ∈ S := mem_filter.mpr ⟨mem_univ _, linear_extend sep
    (fun x hx => by have := h x (mem_words.mpr hx); omega)⟩
  have hl : E < E ⊔ Submodule.span K {z} := lt_of_le_not_ge le_sup_left
    (fun le => hn (le (Submodule.mem_sup_right (Submodule.mem_span_singleton_self z))))
  exact (Submodule.finrank_lt_finrank_of_lt hl).not_ge (hm _ hi)

lemma volume_mono {m n : ℕ} (h : m ≤ n) (q r : ℕ) :
    volume m q r ≤ volume n q r :=
  sum_le_sum fun i _ => Nat.mul_le_mul_right _ (Nat.choose_le_choose i h)

lemma weight_cons {n : ℕ} {α : Type*} [Zero α] [DecidableEq α] (x : Fin (n + 1) → α) :
    hammingNorm x = (if x 0 ≠ 0 then 1 else 0) + hammingNorm (fun i : Fin n => x i.succ) := by
  have h {m} (y : Fin m → α) : hammingNorm y = ∑ i, if y i ≠ 0 then 1 else 0 := by
    rw [sum_boole, Nat.cast_id]
    rfl
  rw [h, h, Fin.sum_univ_succ]

variable {n r : ℕ}

/-- Adjoin a column to a parity check map. -/
def extendCheck (H : (Fin n → K) →ₗ[K] (Fin r → K)) (z : Fin r → K) :
    (Fin (n + 1) → K) →ₗ[K] (Fin r → K) where
  toFun x := H (fun i => x i.succ) - x 0 • z
  map_add' := by
    intro x y
    change H ((fun i => x i.succ) + (fun i => y i.succ)) - (x 0 + y 0) • z = _
    rw [map_add, add_smul]
    abel
  map_smul' := by
    intro a x
    change H (a • (fun i => x i.succ)) - (a • x 0) • z =
      a • (H (fun i => x i.succ) - x 0 • z)
    rw [map_smul, smul_sub, smul_eq_mul, mul_smul]

lemma extendCheck_good (H : (Fin n → K) →ₗ[K] (Fin r → K)) (z : Fin r → K)
    (sep : Separated (words H.ker) d)
    (hz : z ∉ (ball (0 : Fin n → K) (d - 2)).image H) :
    Separated (words (extendCheck H z).ker) d := by
  apply linear_separated.mpr
  intro x hx ne
  let y : Fin n → K := fun i => x i.succ
  have h : H y = x 0 • z := sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
  rw [weight_cons]
  by_cases h0 : x 0 = 0
  · rw [h0, zero_smul] at h
    have hy : y ≠ 0 := by
      intro he
      exact ne (funext (Fin.forall_fin_succ.mpr ⟨h0, fun i => congrFun he i⟩))
    simpa [h0] using linear_separated.mp sep y (LinearMap.mem_ker.mpr h) hy
  · rw [ite_eq_left h0]
    change d ≤ 1 + hammingNorm y
    by_contra! hs
    apply hz
    refine mem_image.mpr ⟨(x 0)⁻¹ • y, mem_ball.mpr ?_, ?_⟩
    · rw [hammingDist_zero_left]
      exact hammingNorm_smul_le_hammingNorm.trans (by omega)
    · rw [map_smul, h, inv_smul_smul₀ h0]

theorem varshamov_check (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (n r d : ℕ) (h : volume (n - 1) (Fintype.card K) (d - 2) < Fintype.card K ^ r) :
    ∃ H : (Fin n → K) →ₗ[K] (Fin r → K), Separated (words H.ker) d := by
  induction n with
  | zero =>
    refine ⟨0, linear_separated.mpr fun x _ hx => ?_⟩
    exact (hx (Subsingleton.elim _ _)).elim
  | succ m ih =>
    rw [Nat.add_sub_cancel] at h
    obtain ⟨H,hH⟩ := ih ((volume_mono (Nat.sub_le m 1) _ _).trans_lt h)
    have hc : ((ball (0 : Fin m → K) (d - 2)).image H).card <
        (univ : Finset (Fin r → K)).card := by
      refine card_image_le.trans_lt ?_
      rw [ball_card, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      exact h
    obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card hc
    exact ⟨extendCheck H z, extendCheck_good H z hH hz⟩

theorem linear_varshamov (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (n k d : ℕ) (hk : k ≤ n)
    (h : volume (n - 1) (Fintype.card K) (d - 2) < Fintype.card K ^ (n - k)) :
    ∃ D : Submodule K (Fin n → K), Module.finrank K D = k ∧ Separated (words D) d := by
  obtain ⟨H,sep⟩ := varshamov_check K n (n - k) d h
  have hl := H.range.finrank_le
  have hr := H.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at hl hr
  obtain ⟨s,hs,hi⟩ := exists_finset_linearIndependent_of_le_finrank
    (show k ≤ Module.finrank K H.ker by omega)
  let f : s → Fin n → K := H.ker.subtype ∘ Subtype.val
  have hi' : LinearIndependent K f :=
    hi.map' _ (LinearMap.ker_eq_bot.mpr H.ker.subtype_injective)
  have hsub : Submodule.span K (Set.range f) ≤ H.ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact i.val.property
  refine ⟨_, (finrank_span_eq_card hi').trans ((Fintype.card_coe s).trans hs), sep.subset ?_⟩
  exact fun _ hx => mem_words.mpr (hsub (mem_words.mp hx))

end SymmetricTableauxAndCodingBounds.Coding

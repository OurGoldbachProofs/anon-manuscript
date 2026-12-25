import CondensedDeep.IdentityIncidence

/-! Geometric flag transfer, including normalization and empty layers. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
noncomputable section
namespace CondensedDeep.Grass
open Module Finset Submodule Newton Descent
open scoped Classical

variable {q k l r n t : ℕ}

lemma flag_chain (hq : 3 ≤ q) (hk : k ≤ l) (hn : l ≤ n) (t : ℕ) :
    flag q l k t * flag q n k l = flag q n k t := by
  have ha := framePrice_pos hq hk
  have hb := framePrice_pos hq (hk.trans hn)
  rw [framePrice_flag hq,framePrice_flag hq,framePrice_flag hq]
  field_simp

variable [Fact q.Prime] {ι V : Type} [AddCommGroup V] [Module (ZMod q) V] [Fintype V]

theorem flag_transfer (A : ι → ι → Module.End (ZMod q) V)
    (hq : 3 ≤ q) (hd : finrank (ZMod q) V = 2*r) :
    ∀ l ≤ r, ∀ k < l, ∃ g : ℕ → ℝ, (∀ z ≤ k, |g z| ≤ node q k z ^ k) ∧
      mean (test A) l (flag q l k) = mean (test A) k g := by
  intro l hl k hk
  have hp : 2 ≤ (q:ℝ) := by exact_mod_cast (show 2 ≤ q by omega)
  have hu : l ≤ 2*r := by omega
  let F := flag q (2*r) k l
  have hF : 0 < F := flag_positive hp hk.le hu
  let g (z : ℕ) := flag q (2*r) (k+(k-z)) l / F
  refine ⟨g, fun _ hz => flag_ratio_bound hp hz hk.le hl,?_⟩
  funext i j
  let X := ∑ U : Spaces q V l, flag q (2*r) k (test A l U i j)
  let Y := ∑ W : Spaces q V k, flag q (2*r) (k+(k-test A k W i j)) l
  have e : Fintype.card (Spaces q V k) * X = Fintype.card (Spaces q V l) * Y :=
    incidence_equation hq hd (hk.le.trans hu) l (A i j)
  have h₁ : (∑ U : Spaces q V l, flag q l k (test A l U i j)) * F = X := by
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => flag_chain hq hk.le hu _
  have h₂ : (∑ W : Spaces q V k, g (test A k W i j)) * F = Y := by
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => div_mul_cancel₀ _ hF.ne'
  apply mul_right_cancel₀ hF.ne'
  rw [mean,mean,mul_assoc,mul_assoc,h₁,h₂]
  have hl' := spaces_pos hq hd hu
  have hk' := spaces_pos hq hd (hk.le.trans hu)
  rw [← div_eq_inv_mul,← div_eq_inv_mul,div_eq_div_iff hl'.ne' hk'.ne']
  exact (mul_comm ..).trans (e.trans (mul_comm ..))

lemma test_le (A : ι → ι → Module.End (ZMod q) V) (l : ℕ)
    (U : Spaces q V l) (i j : ι) : test A l U i j ≤ l :=
  (entryMap (A i j) U.val).ker.finrank_le.trans_eq U.property

end CondensedDeep.Grass

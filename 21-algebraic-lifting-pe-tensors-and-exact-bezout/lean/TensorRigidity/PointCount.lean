import TensorRigidity.Stratum
import TensorRigidity.PencilBridge
import TensorRigidity.PencilList

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace TensorRigidity.Chart
open Minor Separate Pencil Finset Matrix
open scoped Classical

abbrev Types (r : ℕ) := Fin r × Fin (r*r+1)

def degree (K : Type) [Field K] [Fintype K] (r : ℕ) :=
  univ.sup (fun a : Types r => powerBound K (a.1.val+1) a.2.val)

def factor (q r : ℕ) :=
  1 + ∑ a : Types r, cost q (a.1.val+1) a.2.val

def cap (K : Type) [Field K] [Fintype K] (r n : ℕ) :=
  factor (Fintype.card K) r * (n + degree K r).choose (degree K r)

variable {K ι E τ J : Type} [Field K] [Fintype ι] {r d n : ℕ}

theorem affine_coordinates {α : Type}
    (U : (ι → K) →ₗ[K] Matrix ι α K) (B : Matrix ι α K) (z : E → ι → K)
    (i : ι) (j : α) :
    (fun e => (U (z e) + B) i j) ∈ stage (fun i t => z t i) := by
  let y := fun i t => z t i
  have eq : (fun e => (U (z e) + B) i j) =
      (∑ a, (U (Pi.basisFun K ι a) i j) • y a) + (B i j) • (1 : E → K) := by
    funext t
    have h := congrArg U ((Pi.basisFun K ι).sum_repr (z t))
    simp only [map_sum, map_smul, Pi.basisFun_repr] at h
    rw [← h]
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
    exact congrArg (· + B i j) (sum_congr rfl fun _ _ => mul_comm _ _)
  rw [eq]
  exact Submodule.add_mem _ (Submodule.sum_mem _ fun a _ =>
    Submodule.smul_mem _ _ (coord_stage y a)) (Submodule.smul_mem _ _ (one_stage y))

variable [Fintype K] [Fintype E] [Fintype τ]

theorem count_all (y : ι → E → K) (hy : Function.Injective fun t => fun i => y i t)
    (g : K ≃+* K) (M : E → Matrix ι (ι × τ) K)
    (ha : ∀ i j, (fun t => M t i j) ∈ stage y)
    (hr : ∀ t, (M t).rank ≤ r)
    (he : ∀ t, LinearMap.range (swapFirst (M t)).mulVecLin = LinearMap.range (M t).mulVecLin)
    (f : τ → MvPolynomial ι K) (hf : ∀ t, Form (M t) f (fun i => g (y i t)) d) :
    Fintype.card E ≤ cap K r (Fintype.card ι) := by
  let w := fun t i => g (y i t)
  have pos (t) (ht : w t ≠ 0) : 0 < (M t).rank := by
    have h : w t ∈ LinearMap.range (M t).mulVecLin := by
      rw [Matrix.range_mulVecLin]
      exact form_support _ _ _ _ (hf t)
    let v : LinearMap.range (M t).mulVecLin := ⟨w t,h⟩
    have hn : v ≠ 0 := fun e => ht (congrArg Subtype.val e)
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨v,hn⟩
  have h2 (t) : (flattenTwo (M t)).rank ≤ r*r :=
    (two_slot_rank_le (M t) rfl (he t)).trans (Nat.mul_le_mul (hr t) (hr t))
  let tagger (t : E) : Option (Types r) :=
    if h : w t = 0 then none else some
      (⟨(M t).rank - 1, by have := pos t h; have := hr t; omega⟩,
       ⟨(flattenTwo (M t)).rank, Nat.lt_succ_of_le (h2 t)⟩)
  let F (a) := {t // tagger t = a}
  have zero : Fintype.card (F none) ≤ 1 := by
    have h (v : F none) : w v.val = 0 := by
      by_contra h
      have e := v.property
      simp [tagger, h] at e
    apply Fintype.card_le_one_iff.mpr
    intro v z
    exact Subtype.ext (hy (funext fun i => g.injective (congrFun ((h v).trans (h z).symm) i)))
  let D := degree K r
  let N := (Fintype.card ι + D).choose D
  have hp : 1 ≤ N := Nat.choose_pos (Nat.le_add_left _ _)
  have bound (a : Types r) : Fintype.card (F (some a)) ≤
      cost (Fintype.card K) (a.1.val+1) a.2.val * N := by
    let v := fun t : F (some a) => t.val
    have h (t : F (some a)) : w (v t) ≠ 0 ∧ (M (v t)).rank = a.1.val+1 ∧
        (flattenTwo (M (v t))).rank = a.2.val := by
      have e : tagger (v t) = some a := t.property
      unfold tagger at e
      split at e
      · contradiction
      · rename_i hn
        have h₁ := congrArg (fun b : Types r => b.1.val) (Option.some.inj e)
        have h₂ := congrArg (fun b : Types r => b.2.val) (Option.some.inj e)
        exact ⟨hn, (Nat.sub_add_cancel (pos _ hn)).symm.trans (congrArg (· + 1) h₁), h₂⟩
    have hb := stratum (fun i t => y i (v t)) (fun _ _ e => Subtype.ext (hy e))
      g (fun t => (h t).1) (fun t => M (v t)) (fun i j => restrict_stage y v _ (ha i j))
      (0 : Fin (a.1.val+1)) rfl (fun t => (h t).2.1) (fun t => (h t).2.2)
      (fun t => he (v t)) f (fun t => hf (v t))
    have hd : powerBound K (a.1.val+1) a.2.val ≤ D :=
      le_sup (f := fun z : Types r => powerBound K (z.1.val+1) z.2.val) (mem_univ a)
    apply hb.trans
    apply Nat.mul_le_mul_left
    unfold N
    rw [← Nat.choose_symm_add, ← Nat.choose_symm_add (b := D)]
    exact Nat.choose_le_choose _ (Nat.add_le_add_left hd _)
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv tagger), Fintype.card_sigma,
    Fintype.sum_option]
  unfold cap factor
  rw [add_mul, one_mul, sum_mul]
  exact Nat.add_le_add (zero.trans hp) (sum_le_sum fun a _ => bound a)

variable [Fintype J] [DecidableEq J] {p e : ℕ} [ExpChar K p]

theorem affine_bound (j : J) (hd : Fintype.card (Option J) = p ^ e)
    (U : (ι → K) →ₗ[K] Matrix ι (J → ι) K) (B : Matrix ι (J → ι) K)
    (hf : ∀ y, HasForm (U y + B) y) (hs : ∀ y, TransitiveSlots (U y + B)) (r : ℕ) :
    Nat.card {y // (U y + B).rank ≤ r} ≤ cap K r (Fintype.card ι) := by
  let S := {y // (U y + B).rank ≤ r}
  let M (v : S) := peel j (U v + B)
  have ha (i l) : (fun t => M t i l) ∈ stage (fun i (t : S) => t.val i) := by
    unfold M
    simp only [map_add]
    exact affine_coordinates ((peel j).comp U) _ (fun t : S => t.val) i l
  rw [Nat.card_eq_fintype_card]
  exact count_all (fun i (t : S) => t.val i) (fun _ _ h => Subtype.ext h)
    (iterateFrobeniusEquiv K p e).symm M ha
    (fun t => (peel_rank j _).le.trans t.property)
    (fun t => peel_support j _ (hs t)) (tailMonomial j)
    (fun t => peel_form j _ _ (hf t) hd)

theorem all_centers (j : J) (hd : Fintype.card (Option J) = p ^ e)
    (T : (ι → K) →ₗ[K] Matrix ι (J → ι) K) (hf : ∀ y, HasForm (T y) y)
    (hs : ∀ y, TransitiveSlots (T y)) (D : Matrix ι (J → ι) K) (r : ℕ) :
    Nat.card {y // (T y - D).rank ≤ r} ≤
      Fintype.card K ^ r * cap K r (Fintype.card ι) := by
  apply arbitrary_center hd T hf hs _ D
  intro k hk U B h₁ h₂
  have h := affine_bound j hd U B h₁ h₂ r
  rw [Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (Nat.add_le_add_right hk _)))

theorem polynomial (K : Type) [Field K] [Fintype K] (r n : ℕ) (hn : 0 < n) :
    cap K r n ≤ (factor (Fintype.card K) r * (1 + degree K r) ^ degree K r) * n ^ degree K r := by
  unfold cap
  rw [mul_assoc, ← mul_pow]
  refine Nat.mul_le_mul_left _ ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left ?_ _))
  rw [add_mul, one_mul]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hn) _

theorem degree_one (K : Type) [Field K] [Fintype K] : degree K 1 = 1 := by
  apply le_antisymm
  · apply Finset.sup_le
    rintro ⟨i,j⟩ _
    fin_cases i
    simp [powerBound, exponent]
  · have e : powerBound K (0+1) 0 = 1 := by simp [powerBound, exponent]
    exact e.ge.trans (le_sup (s := univ) (f := fun a : Types 1 =>
      powerBound K (a.1.val+1) a.2.val) (mem_univ (0,0)))

theorem degree_two (K : Type) [Field K] [Fintype K] : degree K 2 = 2 := by
  apply le_antisymm
  · apply Finset.sup_le
    rintro ⟨i,j⟩ _
    fin_cases i <;> simp [powerBound, exponent]
  · have e : powerBound K (1+1) 0 = 2 := by simp [powerBound]
    exact e.ge.trans (le_sup (s := univ) (f := fun a : Types 2 =>
      powerBound K (a.1.val+1) a.2.val) (mem_univ (1,0)))

end TensorRigidity.Chart

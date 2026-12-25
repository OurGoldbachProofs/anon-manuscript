import Char2Symplectic.Relations

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic
open Matrix Polynomial
variable {ι κ E F K : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Field K] [AddCommGroup E] [Module K E]

theorem avoid (X Z : E →ₗ[K] (ι → K)) (hx : Function.Injective X)
    (B : Matrix ι ι K) (hb : B.det ≠ 0) [Fintype K]
    (hr : Fintype.card ι < Fintype.card K) :
    ∃ a : K, ∀ v, Z v + (a • B) *ᵥ X v = 0 → v = 0 := by
  obtain ⟨g,hg⟩ := X.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hx)
  let A := (Z.comp g).toMatrix'
  have ha (v) : A *ᵥ X v = Z v := by
    rw [← toLin'_apply,toLin'_toMatrix',LinearMap.comp_apply,
      show g (X v) = v from DFunLike.congr_fun hg v]
  have hex : ∃ a : K, (A + a • B).det ≠ 0 := by
    by_contra! h
    have hz : (line A B).det = 0 := by
      apply eq_of_natDegree_lt_card_of_eval_eq _ _ (Function.injective_id (α := K))
      · intro a
        rw [eval_zero]
        change evalRingHom a _ = _
        rw [RingHom.map_det,evalLine,h]
      simpa using lt_of_le_of_lt ((lineDegree A B).trans B.rank_le_card_width) hr
    apply hb
    rw [← coeff_det_X_add_C_card B A,add_comm]
    change (line A B).det.coeff _ = _
    rw [hz,coeff_zero]
  obtain ⟨a,ha'⟩ := hex
  refine ⟨a,fun v hv => hx ?_⟩
  rw [map_zero]
  exact (detKernel _).mp ha' _ (by rw [add_mulVec,ha,hv])

namespace Selection

variable (X Z : κ → E →ₗ[K] (ι → K)) (B : κ → Matrix ι ι K)

def Success (z : κ → K) : Prop :=
  ∀ v, (∀ i, Z i v + (z i • B i) *ᵥ X i v = 0) → v = 0

/-- Even without isotropy or any restriction on the off-diagonal blocks. -/
theorem subcritical [Fintype K] (hx : ∀ v, (∀ i, X i v = 0) → v = 0)
    (hb : ∀ i, (B i).det ≠ 0) (hr : Fintype.card ι < Fintype.card K) :
    ∃ z, Success X Z B z := by
  classical
  have step (S : Finset κ) : ∃ z : κ → K, ∀ v : E,
      (∀ i ∈ S, Z i v + (z i • B i) *ᵥ X i v = 0) →
      (∀ i ∉ S, X i v = 0) → v = 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0,fun v _ h => hx v (fun i => h i (by simp))⟩
    | @insert i S hi ih =>
      obtain ⟨z,hz⟩ := ih
      let W := (⨅ j ∈ S, LinearMap.ker (Z j + (z j • B j).mulVecLin.comp (X j))) ⊓
        (⨅ j ∉ insert i S, LinearMap.ker (X j))
      have hW (v : E) : v ∈ W ↔
          (∀ j ∈ S, Z j v + (z j • B j) *ᵥ X j v = 0) ∧
          (∀ j ∉ insert i S, X j v = 0) := by
        simp only [W,Submodule.mem_inf,Submodule.mem_iInf,LinearMap.mem_ker]; rfl
      have inj : Function.Injective ((X i).comp W.subtype) := by
        apply LinearMap.ker_eq_bot.mp
        rw [LinearMap.ker_eq_bot']
        rintro ⟨v,hv⟩ he
        obtain ⟨h1,h2⟩ := (hW v).mp hv
        apply Subtype.ext
        apply hz v h1
        intro j hj
        by_cases h : j = i
        · subst j; exact he
        exact h2 j (by simp [h,hj])
      obtain ⟨a,ha⟩ := avoid _ ((Z i).comp W.subtype) inj _ (hb i) hr
      refine ⟨Function.update z i a,fun v hv hv' => ?_⟩
      have hw : v ∈ W := (hW v).mpr ⟨fun j hj => by
        simpa [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
          using hv j (Finset.mem_insert_of_mem hj),hv'⟩
      have he : Z i v + (a • B i) *ᵥ X i v = 0 := by simpa using hv i (by simp)
      exact congrArg Subtype.val (ha ⟨v,hw⟩ he)
  obtain ⟨z,hz⟩ := step Finset.univ
  exact ⟨z,fun v hv => hz v (fun i _ => hv i) (by simp)⟩

variable [CharP K 2] [Field F] [Fintype F]
variable (d : κ → ι → K)

def LiftSuccess (q : ℕ) (z : κ → K) : Prop :=
  ∀ v, (∀ i, Z i v + bend q (B i) (d i) (z i) *ᵥ X i v = 0) → v = 0

/-- Exact descent, at equality as well. The domain may already be over an extension. -/
theorem transfer (f : F →+* K)
    (hs : ∀ u v, ∑ i, (X i u ⬝ᵥ Z i v + Z i u ⬝ᵥ X i v) = 0)
    (hb : ∀ i, (B i)ᵀ = B i) (hd : ∀ i j, d i j ^ 2 = B i j j)
    (hr : Fintype.card ι ≤ Fintype.card F) :
    (∃ z, LiftSuccess X Z B d (Fintype.card F) z) ↔
      ∃ a : κ → F, Success X Z B (f ∘ a) := by
  classical
  let q := Fintype.card F
  have he (i : κ) (a : F) : bend q (B i) (d i) (f a) = f a • B i := by
    rw [bend,← map_pow,show a ^ q = a from FiniteField.pow_card a,
      CharTwo.add_self_eq_zero,zero_smul,add_zero]
  constructor
  · intro h
    have step (S : Finset κ) : ∃ z, LiftSuccess X Z B d q z ∧ ∀ j ∈ S, ∃ a, z j = f a := by
      induction S using Finset.induction_on with
      | empty =>
        obtain ⟨z,hz⟩ := h
        exact ⟨z,hz,by simp⟩
      | @insert i S hi ih =>
        obtain ⟨z,hz,hb'⟩ := ih
        let M := fun j => bend q (B j) (d j) (z j)
        let W := ⨅ j, ⨅ (_ : j ≠ i), LinearMap.ker (Z j + (M j).mulVecLin.comp (X j))
        have hW (v : E) : v ∈ W ↔ ∀ j, j ≠ i → Z j v + M j *ᵥ X j v = 0 := by
          simp only [W,Submodule.mem_iInf,LinearMap.mem_ker]; rfl
        have localIso (u v : W) : X i u ⬝ᵥ Z i v = Z i u ⬝ᵥ X i v := by
          have hsum := hs u v
          rw [Finset.sum_eq_single i] at hsum
          · exact CharTwo.add_eq_zero.mp hsum
          · intro j _ hj
            have hu : Z j u = M j *ᵥ X j u := funext fun l =>
              CharTwo.add_eq_zero.mp (congrFun ((hW u).mp u.property j hj) l)
            have hv : Z j v = M j *ᵥ X j v := funext fun l =>
              CharTwo.add_eq_zero.mp (congrFun ((hW v).mp v.property j hj) l)
            rw [hu,hv,symPair (show (M j)ᵀ = M j from bendSym (hb j) _ _ _),
              CharTwo.add_self_eq_zero]
          · simp
        have good (v : W) (hv : Z i v + M i *ᵥ X i v = 0) : v = 0 := by
          apply Subtype.ext
          refine hz v fun j => ?_
          by_cases h : j = i
          · subst j; exact hv
          exact (hW v).mp v.property j h
        obtain ⟨a,ha⟩ := relationDescent f ((X i).comp W.subtype) ((Z i).comp W.subtype)
          localIso _ (hb i) _ (hd i) hr (z i) good
        refine ⟨Function.update z i (f a),?_,?_⟩
        · intro v hv
          have hw := (hW v).mpr fun j hj => by simpa [Function.update_of_ne hj,M] using hv j
          have hh : Z i v + (f a • B i) *ᵥ X i v = 0 := by simpa [he] using hv i
          exact congrArg Subtype.val (ha ⟨v,hw⟩ hh)
        · intro j hj
          rcases Finset.mem_insert.mp hj with h|h
          · subst j; exact ⟨a,by simp⟩
          rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ h))]
          exact hb' j h
    obtain ⟨z,hz,hf⟩ := step Finset.univ
    choose a ha using fun i => hf i (Finset.mem_univ _)
    refine ⟨a,fun v hv => hz v fun i => ?_⟩
    rw [ha,he]; exact hv i
  · rintro ⟨a,ha⟩
    refine ⟨f ∘ a,fun v hv => ha v fun i => ?_⟩
    simpa only [Function.comp_apply, he, q] using hv i

end Selection
end Char2Symplectic

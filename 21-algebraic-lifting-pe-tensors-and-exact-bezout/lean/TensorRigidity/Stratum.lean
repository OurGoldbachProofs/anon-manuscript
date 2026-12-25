import TensorRigidity.ChartBound
import TensorRigidity.MinorCore
import TensorRigidity.SeparateFactor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace TensorRigidity.Chart
open Minor Separate Finset Matrix
open scoped Classical

variable {K E E' ι τ : Type} [Field K] {s b d : ℕ}

theorem restrict_stage (y : ι → E → K) (r : E' → E) (v : E → K)
    (h : v ∈ stage y) : (fun e => v (r e)) ∈ stage (fun i e => y i (r e)) := by
  induction h using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨j,rfl⟩ := ha
    apply Submodule.subset_span
    exact ⟨j, by cases j <;> rfl⟩
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
  | smul a _ _ h => exact Submodule.smul_mem _ a h

theorem comb_stage {α ν : Type} [Fintype α] (y : ι → E → K) (M : E → Matrix ι α K)
    (ha : ∀ i j, (fun t => M t i j) ∈ stage y) (U : Matrix α ν K) (i : ι) (a : ν) :
    (fun t => (M t * U) i a) ∈ stage y := by
  have e : (fun t => (M t * U) i a) = ∑ j, U j a • (fun t => M t i j) := by
    funext t
    simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [e]
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (ha _ _))

theorem read_pair [Fintype τ] (M : Matrix ι (ι × τ) K) (Y : Matrix ι (Fin s) K)
    (B : Fin b → Matrix (Fin s) (Fin s) K) (Z : Matrix (Fin b) τ K)
    (hm : ∀ i j t, M i (j,t) = ∑ k, (Y * B k * Y.transpose) i j * Z k t)
    (V : Matrix τ (Fin b) K) (hv : Z * V = 1) (i j : ι) (k : Fin b) :
    (Y * B k * Y.transpose) i j = ((Matrix.of fun i t => M i (j,t)) * V) i k := by
  let C : Matrix ι (Fin b) K := Matrix.of fun i l => (Y * B l * Y.transpose) i j
  have eq : (Matrix.of fun i t => M i (j,t)) = C * Z := by
    ext i t
    exact hm i j t
  rw [eq, Matrix.mul_assoc C, hv, Matrix.mul_one]
  rfl

theorem pair_entry (Y : E → Matrix ι (Fin s) K) (B : Matrix (Fin s) (Fin s) K)
    (i j : ι) (e : E) :
    pair (algebraMap K (E → K)) B (fun a x => Y x i a) (fun a x => Y x j a) e =
      (Y e * B * (Y e).transpose) i j := by
  simp only [pair, Finset.sum_apply, Pi.mul_apply, Matrix.mul_apply, transpose_apply, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
    rename_i a _ b _
    change B b a * (Y e i b * Y e j a) = Y e i b * B b a * Y e j a
    ring

variable [Fintype K] [Fintype ι] [Fintype τ] [Fintype E]

def cost (q s b : ℕ) := q ^ (s*s) * q ^ (b*b) * q ^ (s*s*b)

theorem stratum (y : ι → E → K) (hy : Function.Injective fun t => fun i => y i t)
    (g : K ≃+* K) (hn : ∀ t, (fun i => g (y i t)) ≠ 0)
    (M : E → Matrix ι (ι × τ) K) (ha : ∀ i j, (fun t => M t i j) ∈ stage y)
    (u : Fin s) (hu : u.val = 0)
    (hs : ∀ t, (M t).rank = s) (hb : ∀ t, (flattenTwo (M t)).rank = b)
    (he : ∀ t, LinearMap.range (swapFirst (M t)).mulVecLin = LinearMap.range (M t).mulVecLin)
    (f : τ → MvPolynomial ι K) (hf : ∀ t, Form (M t) f (fun i => g (y i t)) d) :
    Fintype.card E ≤ cost (Fintype.card K) s b *
      (Fintype.card ι + powerBound K s b).choose (powerBound K s b) := by
  have hw (t : E) : (fun i => g (y i t)) ∈ LinearMap.range (M t).mulVecLin := by
    rw [Matrix.range_mulVecLin]
    exact form_support _ _ _ _ (hf t)
  choose Y D Z B P hcol hY hD hM hZ hB hk _ using fun t =>
    factor_tensor (M t) _ u (hs t) (hb t) (hw t) (hn t) (he t)
  obtain ⟨U,S,hS,hU⟩ := choose_right_projection D hD
  obtain ⟨V,T,hT,hV⟩ := choose_right_projection (fun e : S => Z e) (fun e => hZ e)
  let A := Fin b → Matrix (Fin s) (Fin s) K
  obtain ⟨B₀,R,hR,hr⟩ := choose_fiber (fun _ : T => AddMonoidHom.id A)
    (fun _ => Function.surjective_id) (fun t => B t.val.val)
  let r := fun t : R => t.val.val.val
  have inj : Function.Injective r :=
    fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext h))
  have fixB (t : R) : B₀ = B (r t) := hr _ t.property
  let x := fun i t => y i (r t)
  let w := fun i t => g (x i t)
  let W := fun i a t => Y (r t) i a
  have hi : Function.Injective fun t => fun i => w i t :=
    fun _ _ h => inj (hy (funext fun i => g.injective (congrFun h i)))
  have hw' (i : ι) : W i u = w i := funext fun t => congrFun (hcol (r t)) i
  have hm : ∀ i j, (fun t => M (r t) i j) ∈ stage x :=
    fun i j => restrict_stage y r _ (ha i j)
  have hW (i a) : W i a ∈ stage x := by
    have ee : W i a = fun t => (M (r t) * U) i a := by
      funext t
      rw [hM, Matrix.mul_assoc, hU _ t.val.val.property, Matrix.mul_one]
    rw [ee]
    exact comb_stage x _ hm U i a
  have hst : stage x = stage w := stage_eq x g (fun i => by change w i ∈ stage x; rw [← hw']; exact hW i u)
  have hpair (k i j) : pair (algebraMap K (↥R → K)) (B₀ k) (W i) (W j) ∈ stage w := by
    rw [← hst]
    let L := fun t : R => Matrix.of fun i v => M (r t) i (j,v)
    have eq : pair (algebraMap K (↥R → K)) (B₀ k) (W i) (W j) = fun t => (L t * V) i k := by
      funext t
      rw [fixB t, pair_entry (fun a => Y (r a)) _ i j t]
      exact read_pair _ _ _ _ (hB (r t)) _ (hV _ t.val.property) i j k
    rw [eq]
    exact comb_stage x L (fun i v => hm i (j,v)) V i k
  have hcount : Fintype.card R ≤
      (Fintype.card ι + powerBound K s b).choose (powerBound K s b) := by
    cases isEmpty_or_nonempty R with
    | inl h => simp
    | inr h =>
      obtain ⟨t⟩ := h
      apply chart_count (d := d) w hi W u hu hw' (fun i a => hst ▸ hW i a) B₀ _ _ hpair
      · rw [fixB t]
        exact hk _
      · rw [fixB t]
        exact core_power _ _ _ _ (hf (r t)) _ u (hY _) (hcol _) _ _ (hB _)
  have hc : Fintype.card A = Fintype.card K ^ (s*s*b) := by
    unfold A
    rw [Fintype.card_fun, ← Fintype.card_congr Matrix.of, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, pow_mul, pow_mul]
  rw [hc, Fintype.card_coe] at hR
  rw [Fintype.card_coe, Fintype.card_fin] at hT
  rw [Fintype.card_fin] at hS
  rw [Fintype.card_coe] at hcount
  refine hS.trans ((Nat.mul_le_mul_right _ hT).trans
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hR)).trans ?_))
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcount))).trans ?_
  unfold cost
  exact le_of_eq (by ac_rfl)

end TensorRigidity.Chart

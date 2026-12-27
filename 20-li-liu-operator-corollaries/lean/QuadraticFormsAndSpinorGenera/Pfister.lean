import QuadraticFormsAndSpinorGenera.Roundness
import QuadraticFormsAndSpinorGenera.Hyperbolic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace QuadraticFormsAndSpinorGenera
namespace Pfister

noncomputable section

universe u v
variable {K : Type u} [Field K]

/-- Binary choices for the n tensor factors. -/
def Index : ℕ → Type
  | 0 => Unit
  | n + 1 => Index n ⊕ Index n

instance indexFintype : (n : ℕ) → Fintype (Index n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 =>
    letI := indexFintype n
    inferInstanceAs (Fintype (Index n ⊕ Index n))

theorem card_index (n : ℕ) : Fintype.card (Index n) = 2 ^ n := by
  induction n with
  | zero => change Fintype.card Unit = _; simp
  | succ n ih =>
    change Fintype.card (Index n ⊕ Index n) = _
    rw [Fintype.card_sum, ih, pow_succ, mul_two]

/-- Tensor coefficients, using the convention ⟨1,−a⟩. -/
def weight : {n : ℕ} → (Fin n → Kˣ) → Index n → Kˣ
  | 0, _ => fun _ => 1
  | n + 1, c =>
    let w := weight (n := n) (fun i => c i.succ)
    Sum.elim w (fun i => -c 0 * w i)

variable {n : ℕ}

def coeff (c : Fin n → Kˣ) (i : Index n) : K := weight c i

def form (c : Fin n → Kˣ) : QuadraticForm K (Index n → K) :=
  QuadraticMap.weightedSumSquares K (coeff c)

theorem form_apply (c : Fin n → Kˣ) (x : Index n → K) :
    form c x = ∑ i, coeff c i * x i ^ 2 := by
  simp only [form, QuadraticMap.weightedSumSquares_apply, smul_eq_mul, pow_two]

theorem form_zero (c : Fin 0 → Kˣ) (x : Index 0 → K) :
    form c x = x () ^ 2 := by
  rw [form_apply]
  change (∑ i : Unit, (1 : K) * x i ^ 2) = _
  simp

theorem dimension (K : Type u) [Field K] (n : ℕ) :
    Module.finrank K (Index n → K) = 2 ^ n := by
  rw [Module.finrank_fintype_fun_eq_card, card_index]

def splitIndex (K : Type u) [Field K] (n : ℕ) :
    (Index (n + 1) → K) ≃ₗ[K] ((Index n → K) × (Index n → K)) :=
  LinearEquiv.sumArrowLequivProdArrow (Index n) (Index n) K K

theorem form_succ (c : Fin (n+1) → Kˣ) (x : Index (n+1) → K) :
    form c x = double (form (fun i : Fin n => c i.succ)) (c 0) (splitIndex K n x) := by
  rw [form_apply, double_apply, form_apply, form_apply]
  have split : ∀ (g : Index (n+1) → K), ∑ i, g i =
      (∑ i : Index n, g (Sum.inl i)) + ∑ i : Index n, g (Sum.inr i) :=
    fun g => Fintype.sum_sum_type g
  rw [split, sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  change ((-c 0 * weight (fun j : Fin n => c j.succ) i : Kˣ) : K) * x (Sum.inr i) ^ 2 =
    -((c 0 : K) * ((weight (fun j : Fin n => c j.succ) i : K) * x (Sum.inr i) ^ 2))
  rw [Units.val_mul, Units.val_neg]
  ring

theorem represents_one (c : Fin n → Kˣ) : ∃ x, form c x = 1 := by
  induction n with
  | zero => exact ⟨fun _ => 1, by simp [form_zero]⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih (fun i => c i.succ)
    refine ⟨(splitIndex K n).symm (x,0), ?_⟩
    rw [form_succ, LinearEquiv.apply_symm_apply, double_apply]
    simp [hx]

theorem similar_values (c : Fin n → Kˣ) : SimilarValues (form c) := by
  induction n with
  | zero =>
    intro x hx
    rw [form_zero] at hx ⊢
    have hn : x () ≠ 0 := by simpa using hx
    refine ⟨LinearEquiv.smulOfNeZero K _ (x ()) hn, fun y => ?_⟩
    rw [form_zero, form_zero]
    exact mul_pow (x ()) (y ()) 2
  | succ n ih =>
    intro x hx
    rw [form_succ] at hx ⊢
    refine transfer_similar (splitIndex K n).symm ?_
      ((ih (fun i => c i.succ)).doubling (c 0).ne_zero _ hx)
    intro z
    rw [form_succ, LinearEquiv.apply_symm_apply]

theorem round (c : Fin n → Kˣ) {a : K} (ha : a ≠ 0) :
    (∃ x, form c x = a) ↔ Similar (form c) a := by
  constructor
  · rintro ⟨x,rfl⟩
    exact similar_values c x ha
  · rintro ⟨e,he⟩
    obtain ⟨x,hx⟩ := represents_one c
    exact ⟨e x, by rw [he,hx,mul_one]⟩

theorem multiplicative (c : Fin n → Kˣ) (x y : Index n → K) :
    ∃ z, form c z = form c x * form c y := by
  by_cases hx : form c x = 0
  · exact ⟨0, by rw [hx,zero_mul,QuadraticMap.map_zero]⟩
  obtain ⟨e,he⟩ := similar_values c x hx
  exact ⟨e y, he y⟩

def values (c : Fin n → Kˣ) : Subgroup Kˣ where
  carrier := {a | ∃ x, form c x = (a : K)}
  one_mem' := represents_one c
  mul_mem' := by
    rintro a b ⟨x,hx⟩ ⟨y,hy⟩
    obtain ⟨z,hz⟩ := multiplicative c x y
    exact ⟨z, by rw [hz,hx,hy,Units.val_mul]⟩
  inv_mem' := by
    intro a ha
    obtain ⟨e,he⟩ := (round c a.ne_zero).mp ha
    obtain ⟨x,hx⟩ := represents_one c
    refine ⟨e.symm x, ?_⟩
    have h := he (e.symm x)
    rw [e.apply_symm_apply,hx] at h
    apply mul_left_cancel₀ a.ne_zero
    rw [← h, Units.mul_inv]

variable [NeZero (2 : K)]

theorem universal_double {V : Type*} [AddCommGroup V] [Module K V]
    (q : QuadraticForm K V) (one : ∃ x, q x = 1) {a : K} (ha : Similar q a) (t : K) :
    ∃ z, double q a z = t := by
  obtain ⟨x,hx⟩ := one
  obtain ⟨e, he⟩ := ha
  refine ⟨(((t+1)/2) • x, e.symm (((t-1)/2) • x)), ?_⟩
  rw [double_apply]
  dsimp only
  rw [← he, e.apply_symm_apply, q.map_smul, q.map_smul, smul_eq_mul, smul_eq_mul, hx]
  have hn : (2 : K) ≠ 0 := NeZero.ne _
  field_simp
  ring

omit [NeZero (2 : K)] in
theorem factor_or_isotropic (c : Fin (n+1) → Kˣ) (h : ¬ (form c).Anisotropic) :
    Similar (form (fun i : Fin n => c i.succ)) (c 0) ∨
      ¬ (form (fun i : Fin n => c i.succ)).Anisotropic := by
  let d := fun i : Fin n => c i.succ
  by_cases hq : (form d).Anisotropic
  · left
    obtain ⟨z,hz,hval⟩ := (form c).not_anisotropic_iff_exists.mp h
    rw [form_succ, double_apply] at hval
    let w := splitIndex K n z
    have he : form d w.1 = (c 0 : K) * form d w.2 := sub_eq_zero.mp hval
    have h₂ : form d w.2 ≠ 0 := by
      intro hh
      rw [hh,mul_zero] at he
      apply hz
      apply (splitIndex K n).injective
      rw [map_zero]
      exact Prod.ext (hq _ he) (hq _ hh)
    have h₁ : form d w.1 ≠ 0 := by rw [he]; exact mul_ne_zero (c 0).ne_zero h₂
    have hi := (similar_values d w.1 h₁).div (similar_values d w.2 h₂) h₂
    rw [he, mul_div_cancel_right₀ _ h₂] at hi
    exact hi
  exact Or.inr hq

omit [NeZero (2 : K)] in
theorem anisotropic_zero (c : Fin 0 → Kˣ) : (form c).Anisotropic := by
  intro x hx
  rw [form_zero] at hx
  have eq : x () = 0 := by simpa using hx
  exact funext (fun i => by cases i; exact eq)

/-- Isotropy forces the last parameter to be a similarity factor. -/
theorem isotropic_factor (c : Fin (n+1) → Kˣ) (h : ¬ (form c).Anisotropic) :
    Similar (form (fun i : Fin n => c i.succ)) (c 0) := by
  induction n with
  | zero => exact (factor_or_isotropic c h).resolve_right (not_not.mpr (anisotropic_zero _))
  | succ n ih =>
    let d := fun i : Fin (n+1) => c i.succ
    rcases factor_or_isotropic c h with hs | hq
    · exact hs
    obtain ⟨w,hw⟩ := universal_double _ (represents_one _) (ih d hq) (c 0)
    apply (round d (c 0).ne_zero).mp
    exact ⟨(splitIndex K n).symm w, by rw [form_succ, LinearEquiv.apply_symm_apply]; exact hw⟩

theorem split_difference {ι : Type*} [Fintype ι] (w : ι → K) (hw : ∀ i, w i ≠ 0) :
    SplitHyperbolic (fun z : (ι → K) × (ι → K) =>
      (∑ i, w i * z.1 i ^ 2) - ∑ i, w i * z.2 i ^ 2) := by
  let P := (Fintype.equivFin ι).symm
  let U := LinearEquiv.funCongrLeft K K P
  let D : (ι → K) ≃ₗ[K] (ι → K) :=
    LinearEquiv.piCongrRight (fun i => LinearEquiv.smulOfNeZero K K (w i) (hw i))
  have h : (1 : K) - (-1) ≠ 0 := by rw [sub_neg_eq_add, one_add_one_eq_two]; exact NeZero.ne _
  let T := LinearEquiv.ofInjectiveEndo (mix (ι → K) (-1 : K)) (mix_injective h)
  refine ⟨Fintype.card ι, T.trans (U.prodCongr (D.trans U)), fun ⟨x,y⟩ => ?_⟩
  dsimp only
  rw [← Finset.sum_sub_distrib, ← P.sum_comp (fun i => w i * x i ^ 2 - w i * y i ^ 2)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  change w (P i) * x (P i) ^ 2 - w (P i) * y (P i) ^ 2 =
    (x (P i) - -1 * y (P i)) * (w (P i) * (x (P i) - y (P i)))
  ring

theorem isotropic_hyperbolic (c : Fin n → Kˣ) (h : ¬ (form c).Anisotropic) :
    SplitHyperbolic (form c) := by
  cases n with
  | zero => exact (h (anisotropic_zero c)).elim
  | succ n =>
    let d : Fin n → Kˣ := fun i => c i.succ
    obtain ⟨e,he⟩ := isotropic_factor c h
    obtain ⟨m,T,hT⟩ := split_difference (coeff d) (fun i => (weight d i).ne_zero)
    let R := (LinearEquiv.refl K (Index n → K)).prodCongr e
    refine ⟨m, ((splitIndex K n).trans R).trans T, fun x => ?_⟩
    rw [form_succ, double_apply, LinearEquiv.trans_apply, ← hT]
    let w := splitIndex K n x
    change form d w.1 - (c 0 : K) * form d w.2 =
      (∑ i, coeff d i * w.1 i ^ 2) - ∑ i, coeff d i * (e w.2) i ^ 2
    rw [← form_apply, ← form_apply, he]

end
end Pfister
end QuadraticFormsAndSpinorGenera

module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Entropy
open Finset Real
open scoped Classical

/-- The sample type is the support. Observable values may have mass zero. -/
structure Law (Ω : Type) [Fintype Ω] where
  prob : Ω → ℝ
  pos : ∀ ω, 0 < prob ω
  total : ∑ ω, prob ω = 1

variable {Ω α β γ : Type} [Fintype Ω] (P : Law Ω)
def support (X : Ω → α) : Finset α := univ.image X
def mass (X : Ω → α) (x : α) := ∑ w with X w = x, P.prob w
def H (X : Ω → α) := ∑ w, P.prob w * (-log (mass P X (X w)))
def pair (X : Ω → α) (Y : Ω → β) (w : Ω) := (X w, Y w)
def cond (Y : Ω → β) (X : Ω → α) :=
  ∑ w, P.prob w * (-log (mass P (pair X Y) (pair X Y w) / mass P X (X w)))

theorem mem_support (X : Ω → α) (w : Ω) : X w ∈ support X := mem_image_of_mem X (mem_univ w)

theorem mass_nonneg (X : Ω → α) (x : α) : 0 ≤ mass P X x :=
  sum_nonneg fun i _ => (P.pos i).le

theorem mass_pos (X : Ω → α) (w : Ω) : 0 < mass P X (X w) :=
  sum_pos' (fun i _ => (P.pos i).le) ⟨w, by simp, P.pos w⟩

theorem pos_iff (X : Ω → α) (x : α) : 0 < mass P X x ↔ x ∈ support X := by
  constructor
  · contrapose!
    intro h
    have hx : ∀ w, X w ≠ x := by simpa [support] using h
    simp [mass, hx]
  · intro h
    obtain ⟨w, _, rfl⟩ := mem_image.mp h
    exact mass_pos P X w

theorem sum_mass (X : Ω → α) : ∑ x ∈ support X, mass P X x = 1 := by
  exact (sum_fiberwise_of_maps_to (g := X) (s := univ) (fun i _ => mem_support X i)
    P.prob).trans P.total

theorem transfer (X : Ω → α) (f : α → ℝ) :
    ∑ x ∈ support X, mass P X x * f x = ∑ i, P.prob i * f (X i) := by
  apply sum_image'
  intro w _
  unfold mass
  rw [sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem shannon (X : Ω → α) : H P X = -∑ x ∈ support X, mass P X x * log (mass P X x) := by
  rw [transfer P X (fun x => log (mass P X x))]
  simp [H, sum_neg_distrib]

theorem H_congr (X : Ω → α) (Y : Ω → β)
    (h : ∀ w v, X w = X v ↔ Y w = Y v) : H P X = H P Y := by
  unfold H mass
  simp only [h]

theorem H_mono (X : Ω → α) (Y : Ω → β)
    (h : ∀ w v, X w = X v → Y w = Y v) : H P Y ≤ H P X := by
  apply sum_le_sum
  intro w _
  apply mul_le_mul_of_nonneg_left _ (P.pos w).le
  apply neg_le_neg
  exact log_le_log (mass_pos P X w) (sum_le_sum_of_subset_of_nonneg
    (fun i hi => mem_filter.mpr ⟨mem_univ _, h i w (mem_filter.mp hi).2⟩)
    (fun i _ _ => (P.pos i).le))

theorem H_const (x : α) : H P (fun _ => x) = 0 := by simp [H, mass, P.total]

theorem H_nonneg (X : Ω → α) : 0 ≤ H P X :=
  (H_const P ()).symm.le.trans (H_mono P X _ (fun _ _ _ => rfl))

theorem chain (X : Ω → α) (Y : Ω → β) :
    H P (pair X Y) = H P X + cond P Y X := by
  unfold H cond
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  rw [log_div (mass_pos P (pair X Y) w).ne' (mass_pos P X w).ne']
  ring

theorem cond_nonneg (X : Ω → α) (Y : Ω → β) : 0 ≤ cond P Y X := by
  have h := H_mono P (pair X Y) X (fun _ _ h => congrArg Prod.fst h)
  rw [chain] at h
  linarith

theorem tangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * (-log a) ≤ a * (-log b) + (b - a) ∧
    (a * (-log a) = a * (-log b) + (b - a) ↔ a = b) := by
  by_cases h : a = b
  · simp [h]
  have hm := log_lt_sub_one_of_pos (div_pos hb ha) (mt (div_eq_one_iff_eq ha.ne').mp (Ne.symm h))
  rw [log_div hb.ne' ha.ne', lt_sub_iff_add_lt, lt_div_iff₀ ha] at hm
  exact ⟨by linarith, by simp [h]; linarith⟩

theorem gibbs (X : Ω → α) (q : α → ℝ)
    (hp : ∀ w, 0 < q (X w)) (hs : ∑ x ∈ support X, q x ≤ 1) :
    H P X ≤ ∑ w, P.prob w * (-log (q (X w))) ∧
    (H P X = ∑ w, P.prob w * (-log (q (X w))) ↔ ∀ x ∈ support X, mass P X x = q x) := by
  have hh (x : α) (hx : x ∈ support X) : 0 < q x := by
    obtain ⟨w, _, rfl⟩ := mem_image.mp hx
    exact hp w
  have ht := fun x hx => (tangent ((pos_iff P X x).mpr hx) (hh x hx)).1
  have he := sum_eq_sum_iff_of_le ht
  have hl := sum_le_sum ht
  rw [sum_add_distrib, sum_sub_distrib, sum_mass, transfer P X (fun x => -log (mass P X x)),
    transfer P X (fun x => -log (q x))] at he hl
  unfold H
  refine ⟨by linarith, fun h x hx => ?_, fun h => ?_⟩
  · exact (tangent ((pos_iff P X x).mpr hx) (hh x hx)).2.mp (he.mp (by linarith) x hx)
  · exact sum_congr rfl fun i _ => by rw [h _ (mem_support X i)]

theorem maximum (X : Ω → α) :
    H P X ≤ log #(support X) ∧
    (H P X = log #(support X) ↔ ∀ x ∈ support X, mass P X x = (#(support X) : ℝ)⁻¹) := by
  have hs : 0 < (#(support X) : ℝ) := by
    have hn : (support X).Nonempty := by
      by_contra! h
      simpa [h] using sum_mass P X
    exact_mod_cast card_pos.mpr hn
  have h := gibbs P X (fun _ => (#(support X) : ℝ)⁻¹)
    (fun _ => inv_pos.mpr hs) (by simp [mul_inv_cancel₀ hs.ne'])
  simpa [log_inv, ← sum_mul, P.total] using h

def uniform (Ω : Type) [Fintype Ω] [Nonempty Ω] : Law Ω where
  prob _ := (Fintype.card Ω : ℝ)⁻¹
  pos _ := by positivity
  total := by simp

theorem H_uniform [Nonempty Ω] {X : Ω → α} (hi : Function.Injective X) :
    H (uniform Ω) X = log (Fintype.card Ω) := by
  have hmass (w : Ω) : mass (uniform Ω) X (X w) = (Fintype.card Ω : ℝ)⁻¹ := by
    have hh : univ.filter (fun v => X v = X w) = {w} := by ext; simp [hi.eq_iff]
    simp [mass, hh, uniform]
  simp only [H, hmass, log_inv, neg_neg, ← sum_mul, (uniform Ω).total, one_mul]

end InterlacingAndEntropy.Entropy

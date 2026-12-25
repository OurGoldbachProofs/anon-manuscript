import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace CurveEntry

variable {X : Type*} {g : X → X} {W A B : Set X} {C : Set (Set X)}

def contact (g : X → X) (W : Set X) (C : Set (Set X)) : Set X :=
  {x | x ∈ W ∧ ∃ R ∈ C, x ∈ R ∧ ¬ R ⊆ W ∧ g '' R ⊆ W}

def arrives (g : X → X) (W A : Set X) (t : ℕ) : Prop :=
  ∀ i : ℕ, g^[i] '' A ⊆ W ↔ t ≤ i

theorem imageCurve (hC : ∀ R ∈ C, g '' R ∈ C) (ha : A ∈ C) (i : ℕ) :
    g^[i] '' A ∈ C := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [Function.iterate_succ', Set.image_comp]
    exact hC _ ih

theorem firstTime (hw : Set.MapsTo g W W) (h : ∃ i : ℕ, g^[i] '' A ⊆ W) :
    ∃ t, arrives g W A t := by
  classical
  refine ⟨Nat.find h, fun i => ⟨fun hi => Nat.find_min' h hi, ?_⟩⟩
  intro hi
  induction i, hi using Nat.le_induction with
  | base => exact Nat.find_spec h
  | succ i _ ih =>
    rw [Function.iterate_succ', Set.image_comp]
    rintro _ ⟨y,hy,rfl⟩
    exact hw (ih hy)

theorem unequalContact {x : X} {s t : ℕ} (hC : ∀ R ∈ C, g '' R ∈ C) (hb : B ∈ C)
    (ha : arrives g W A s) (hbt : arrives g W B t)
    (hx : x ∈ A) (hy : x ∈ B) (h : s < t) :
    g^[t-1] x ∈ contact g W C := by
  refine ⟨(ha _).mpr (by omega) (Set.mem_image_of_mem _ hx),
    _, imageCurve hC hb (t-1), Set.mem_image_of_mem _ hy,
    fun hsub => ?_, ?_⟩
  · have := (hbt (t-1)).mp hsub
    omega
  · rw [← Set.image_comp, ← Function.iterate_succ']
    exact (hbt _).mpr (by omega)

theorem synchronized {x : X} {s t : ℕ} (hC : ∀ R ∈ C, g '' R ∈ C)
    (ha : A ∈ C) (hb : B ∈ C) (h₁ : arrives g W A s) (h₂ : arrives g W B t)
    (hx : x ∈ A) (hy : x ∈ B) (hout : ∀ i : ℕ, g^[i] x ∉ contact g W C) : s = t := by
  rcases lt_trichotomy s t with h | h | h
  · exact False.elim (hout _ (unequalContact hC hb h₁ h₂ hx hy h))
  · exact h
  · exact False.elim (hout _ (unequalContact hC ha h₂ h₁ hy hx h))

/-- The successor incidence does not supply a rank decrease. This follows
from the shared point avoiding every inverse image of the contact set. -/
theorem noCycle (hC : ∀ R ∈ C, g '' R ∈ C) (hw : Set.MapsTo g W W)
    (s : Finset (Set X)) (hs : s.Nonempty)
    (enter : ∀ R ∈ s, R ∈ C ∧ ∃ i : ℕ, g^[i] '' R ⊆ W)
    (next : ∀ R ∈ s, ∃ Q ∈ C, g '' Q ∈ s ∧
      ∃ x ∈ R, x ∈ Q ∧ x ∉ W ∧ ∀ i : ℕ, g^[i] x ∉ contact g W C) : False := by
  classical
  have ht : ∀ R ∈ s, ∃ t, arrives g W R t := fun R hr => firstTime hw (enter R hr).2
  let T (R : Set X) := if hr : R ∈ s then (ht R hr).choose else 0
  have ht' (R : Set X) (hr : R ∈ s) : arrives g W R (T R) := by
    simpa only [T, dite_eq_left hr] using (ht R hr).choose_spec
  obtain ⟨R,hr,hmin⟩ := Finset.exists_min_image s T hs
  obtain ⟨Q,hq,hq',x,hx,hy,hn,ho⟩ := next R hr
  have hqT : arrives g W Q (T (g '' Q) + 1) := by
    rintro (_ | i)
    · constructor
      · exact fun h => False.elim (hn (h (Set.mem_image_of_mem id hy)))
      · omega
    · rw [Function.iterate_succ, Set.image_comp, ht' _ hq' i]
      omega
  have he := synchronized hC (enter R hr).1 hq (ht' _ hr) hqT hx hy ho
  have hm := hmin _ hq'
  omega

/-- Canonical height reduction for hitting the finite contact set. -/
theorem smallPreimage {H C₀ c d a : ℝ} {n m : ℕ} (hH : 0 ≤ H) (hc : 0 ≤ c)
    (hd : 1 < d) (hm : m ≤ n) (hM : C₀ ≤ d ^ m * c)
    (h : d ^ n * a ≤ C₀ * H) : a ≤ c * H := by
  have hd' := zero_lt_one.trans hd
  apply le_of_mul_le_mul_left _ (pow_pos hd' n)
  rw [← mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_right (hM.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd.le hm) hc)) hH)

#print axioms imageCurve
#print axioms firstTime
#print axioms unequalContact
#print axioms synchronized
#print axioms noCycle
#print axioms smallPreimage
end CurveEntry

namespace QuinticBranches

/-- Orders on a common finite denominator scale. -/
theorem separation {ι : Type*} (step : ι → ι) (different : ι → Prop) (ord : ι → ℕ)
    (pos : ∀ i, different i → 0 < ord i)
    (next : ∀ i, different i → different (step i) ∧ ord i = 5 * ord (step i)) :
    ∀ i, ¬different i := by
  classical
  intro i h
  have hex : ∃ n, ∃ j, different j ∧ ord j = n := ⟨_,i,h,rfl⟩
  obtain ⟨j,hj,e⟩ := Nat.find_spec hex
  have hn := next j hj
  have hm := Nat.find_min' hex (m := ord (step j)) ⟨_,hn.1,rfl⟩
  have hp := pos j hj
  omega

theorem noFiniteBranchValues {α : Type*} (s : Set α) [Finite s] (f : α → α)
    (h : ∀ x ∈ s, ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧ f u = x ∧ f v = x) : s = ∅ := by
  classical
  have ex : ∀ x : s, ∃ y : s, f y = x.val := by
    intro x
    obtain ⟨y,hy,_,_,_,he,_⟩ := h x x.property
    exact ⟨⟨y,hy⟩,he⟩
  let r : s → s := fun x => (ex x).choose
  have hr (x : s) : f (r x) = x.val := (ex x).choose_spec
  have hi : Function.Injective r := fun a b he =>
    Subtype.ext ((hr a).symm.trans (by rw [he, hr]))
  have hs := Finite.surjective_of_injective hi
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨u,hu,v,hv,hne,eu,ev⟩ := h x hx
  obtain ⟨a,ha⟩ := hs ⟨u,hu⟩
  obtain ⟨b,hb⟩ := hs ⟨v,hv⟩
  have eq : a = b := Subtype.ext (by rw [← hr a, ← hr b, ha, hb]; exact eu.trans ev.symm)
  exact hne (congrArg Subtype.val (ha.symm.trans ((congrArg r eq).trans hb)))

theorem degreeMismatch {m δ : ℕ} (hm : 2 ≤ m) (hd : δ < m) :
    max (max (3*m) (2*m+1)) (max 5 (5*δ)) < 4*m+δ := by omega

theorem signedGraphs {K : Type*} [Field K] [CharZero K] (u v : K)
    (hu : u ^ 2 = 1) (hv : v ^ 2 = 1) :
    v * (1 ^ 3 + 1 ^ 5) ^ 2 ≠ u ^ 5 + u ^ 3 + u ^ 2 - 1 := by
  intro h
  have he : 4 * v = 2 * u := by
    rw [show u ^ 5 = u by rw [show 5 = 2 * 2 + 1 by decide, pow_succ, pow_mul, hu]; ring,
      show u ^ 3 = u by rw [pow_succ, hu, one_mul], hu] at h
    linear_combination h
  have hsq := congrArg (fun x : K => x ^ 2) he
  simp only [mul_pow, hu, hv, mul_one] at hsq
  norm_num at hsq

#print axioms separation
#print axioms noFiniteBranchValues
#print axioms degreeMismatch
#print axioms signedGraphs
end QuinticBranches

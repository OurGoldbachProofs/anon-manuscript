module
public import PrescribedAllQGoldbach.Defs
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

@[expose] public section
namespace PrescribedAllQGoldbach
noncomputable section

variable {ι : Type} [DecidableEq ι]

def signSet (s : Finset ι) : ℝ := (-1)^s.card

theorem signedZero (s : Finset ι) :
    ∑ t ∈ s.powerset, signSet t = if s = ∅ then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp [signSet]
  | @insert a s ha _ =>
    rw [Finset.sum_powerset_insert ha]
    have he : ∑ t ∈ s.powerset, signSet (insert a t) = -∑ t ∈ s.powerset, signSet t := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro t ht
      have hn : a ∉ t := fun h => ha ((Finset.mem_powerset.mp ht) h)
      simp [signSet, Finset.card_insert_of_notMem hn, pow_succ]
    simp [he]

def mass (x : ι → ℝ) (t : Finset ι) := ∑ i ∈ t, x i

theorem signedFirst (x : ι → ℝ) (s : Finset ι) :
    ∑ t ∈ s.powerset, signSet t * (1 - mass x t) =
      if s = ∅ then 1 else if s.card = 1 then mass x s else 0 := by
  induction s using Finset.induction_on with
  | empty => simp [signSet, mass]
  | @insert a s ha _ =>
    rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
    have e : ∑ t ∈ s.powerset,
        (signSet t * (1 - mass x t) + signSet (insert a t) * (1 - mass x (insert a t))) =
        (∑ t ∈ s.powerset, signSet t) * x a := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t ht
      have hn : a ∉ t := fun h => ha ((Finset.mem_powerset.mp ht) h)
      simp only [signSet, mass, Finset.card_insert_of_notMem hn, Finset.sum_insert hn, pow_succ]
      ring
    rw [e,signedZero]
    by_cases hs : s = ∅ <;> simp [hs, Finset.card_insert_of_notMem ha, mass]

variable [Fintype ι]

def flipSet : Finset ι ≃ Finset ι := ⟨fun t => tᶜ,fun t => tᶜ,compl_compl,compl_compl⟩

def halfWeight (u : ℝ) := if u < 1/2 then (1:ℝ) else if u = 1/2 then 1/2 else 0

theorem labelledHalf (x : ι → ℝ) (hx : ∑ i, x i = 1) :
    (∑ t : Finset ι, halfWeight (mass x t)) - 1 = 2^(Fintype.card ι) / (2:ℝ) - 1 := by
  have e := Equiv.sum_comp (flipSet (ι := ι)) (fun t => halfWeight (mass x t))
  have he : ∑ t : Finset ι, (halfWeight (mass x tᶜ) + halfWeight (mass x t)) =
      (2:ℝ)^Fintype.card ι := by
    calc
      _ = ∑ _t : Finset ι, (1:ℝ) := by
        apply Finset.sum_congr rfl
        intro t _
        have h : mass x tᶜ + mass x t = 1 := (t.sum_compl_add_sum x).trans hx
        unfold halfWeight
        rcases lt_trichotomy (mass x t) (1/2) with hl|hl|hl
        · rw [ite_eq_left hl, ite_eq_right (by linarith : ¬mass x tᶜ < 1/2), ite_eq_right (by linarith : mass x tᶜ ≠ 1/2), zero_add]
        · rw [hl, show mass x tᶜ = 1/2 by linarith]; norm_num
        · rw [ite_eq_left (by linarith : mass x tᶜ < 1/2), ite_eq_right (by linarith : ¬mass x t < 1/2),
            ite_eq_right (by linarith : mass x t ≠ 1/2), add_zero]
      _ = _ := by simp [Fintype.card_finset]
  rw [Finset.sum_add_distrib] at he
  change ∑ t : Finset ι, halfWeight (mass x tᶜ) = _ at e
  linarith

theorem cutComplement (x : ι → ℝ) (hx : ∑ i, x i = 1) (w : ℝ → ℝ) :
    (∑ t : Finset ι, if mass x t < 51/100 then signSet tᶜ * w (mass x t) else 0) +
    (∑ t : Finset ι, if mass x t ≤ 49/100 then signSet t * w (1-mass x t) else 0) =
    ∑ t : Finset ι, signSet t * w (1-mass x t) := by
  rw [← Equiv.sum_comp (flipSet (ι := ι)) (fun t =>
    if mass x t < 51/100 then signSet tᶜ * w (mass x t) else 0), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  have h : mass x tᶜ = 1 - mass x t := eq_sub_of_add_eq ((t.sum_compl_add_sum x).trans hx)
  simp only [flipSet, Equiv.coe_fn_mk, compl_compl, h]
  split_ifs <;> linarith

theorem labelledCuts [Nonempty ι] (x : ι → ℝ) (hx : ∑ i, x i = 1) :
    (∑ t : Finset ι, if mass x t < 51/100 then signSet tᶜ else 0) +
    (∑ t : Finset ι, if mass x t ≤ 49/100 then signSet t else 0) = 0 ∧
    (∑ t : Finset ι, if mass x t < 51/100 then signSet tᶜ * mass x t else 0) +
    (∑ t : Finset ι, if mass x t ≤ 49/100 then signSet t * (1-mass x t) else 0) =
      if Fintype.card ι = 1 then 1 else 0 := by
  have h := signedFirst x Finset.univ
  have z := signedZero (Finset.univ : Finset ι)
  simp [Finset.powerset_univ, mass, hx, Finset.univ_nonempty.ne_empty] at h z
  constructor
  · simpa [z] using cutComplement x hx (fun _ => 1)
  · exact (cutComplement x hx id).trans h

def kernel (c u v : ℝ) := u*v-c*(u+v)+2*c/3

theorem halfCorrection (m : ℕ) (hm : 1 ≤ m) (hu : m ≤ 5) :
    (if m = 1 then (1:ℝ) else 0) - (2 - (-1:ℝ)^m - (2^m/2-1))/3 =
      if m ≤ 3 then 0 else if m = 4 then 2 else 4 := by
  interval_cases m <;> norm_num

def block (F : ℝ × ℝ → ℝ) (A B : Finset ℝ) := ∑ z ∈ A ×ˢ B, F z

theorem stripExpansion {E : Type} [AddCommGroup E] [Module ℝ E]
    (D : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (Z : ℝ → E) (L J : Finset ℝ) (c : ℝ) :
    block (fun z => kernel c z.1 z.2 * D (Z z.1) (Z z.2)) L J =
    D (∑ u ∈ L, (u-c) • Z u) (∑ v ∈ J, v • Z v) +
    D (∑ u ∈ L, (-c*u+2*c/3) • Z u) (∑ v ∈ J, Z v) := by
  simp only [block, Finset.sum_product, map_sum, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  unfold kernel
  ring

theorem labelledHalfAndOrigin (F : ℝ × ℝ → ℝ) (L J : Finset ℝ) (h : L ⊆ J)
    (c B : ℝ) :
    block F J J =
      (block F L J - c*B/3) + (block F J L - c*B/3) -
      (block F L L - kernel c 0 0 * B) + block F (J \ L) (J \ L) := by
  classical
  have split (A : Finset ℝ) : block F (J \ L) A + block F L A = block F J A := by
    simp only [block, Finset.sum_product]
    exact Finset.sum_sdiff h
  have row (A : Finset ℝ) : block F A (J \ L) + block F A L = block F A J := by
    simp only [block, Finset.sum_product, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_sdiff h)
  unfold kernel
  linarith [split J, split L, row (J \ L)]

end
end PrescribedAllQGoldbach

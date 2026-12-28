module
public import QuarticDelPezzoAndKummerBrauerManin.QdpMasks
public import QuarticDelPezzoAndKummerBrauerManin.QdpMetric

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

abbrev Mark := Masks 1

theorem sixteen : Fintype.card Mark = 16 := mask_count 1

theorem marked_exists (b : Mark) : ∃ x : Pic, degree x = 1 ∧ rul x = fun i => ((b.val i).val : ℤ) :=
  pic_construct _ _ ((mask_parity b.val 1).mp b.property)

noncomputable def line (b : Mark) := Classical.choose (marked_exists b)

theorem line_degree (b : Mark) : degree (line b) = 1 := (Classical.choose_spec (marked_exists b)).1

theorem line_weight (b : Mark) (i : Slot) : weight (line b) i = 2*(b.val i).val - 1 := by
  have h : rul (line b) = fun j => ((b.val j).val : ℤ) := (Classical.choose_spec (marked_exists b)).2
  rw [weight,line_degree,h]

theorem line_injective : Function.Injective line := by
  intro a b h
  apply Subtype.ext
  funext i
  have e := line_weight a i
  rw [h,line_weight] at e
  exact ZMod.val_injective _ (by omega)

def distance (a b : Mark) : ℤ := ∑ i, if a.val i = b.val i then (0:ℤ) else 1

theorem intersection (a b : Mark) : 2 * pair (line a) (line b) = distance a b - 2 := by
  have h := metric (line a) (line b)
  rw [line_degree,line_degree] at h
  have e : (∑ i, weight (line a) i * weight (line b) i) = 5 - 2 * distance a b := by
    unfold distance
    rw [Finset.mul_sum, show (5:ℤ) = ∑ _ : Slot, (1:ℤ) by simp [Slot],
        ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [line_weight,line_weight]
    exact (show ∀ u v : Bit, (2*(u.val:ℤ)-1)*(2*(v.val:ℤ)-1) =
      1 - 2*(if u=v then 0 else 1) by decide) _ _
  omega

theorem line_square (a : Mark) : pair (line a) (line a) = -1 := by
  have h := intersection a a
  simp [distance] at h
  omega

end Qdp

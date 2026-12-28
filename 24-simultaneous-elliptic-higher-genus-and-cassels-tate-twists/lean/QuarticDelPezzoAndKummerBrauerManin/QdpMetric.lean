module
public import QuarticDelPezzoAndKummerBrauerManin.QdpPicard

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

theorem weight_sum (x : Pic) : (∑ i, weight x i) = 4*x.1 - 3*degree x := by
  simp only [weight, Finset.sum_sub_distrib, ← Finset.mul_sum, rul_sum]
  simp
  ring

theorem metric (x y : Pic) :
    4*pair x y = degree x * degree y - ∑ i, weight x i * weight y i := by
  simp only [pair, degree, weight, rul, Fin.sum_univ_five]
  ring

theorem weight_valid (x : Pic) (i : Slot) : weight x i % 2 = degree x % 2 := by
  unfold weight
  omega

theorem weight_construct (v : Slot → ℤ) (d : ℤ)
    (hp : ∀ i, v i % 2 = d % 2) (hs : (∑ i, v i) % 4 = d % 4) :
    ∃ x, degree x = d ∧ weight x = v := by
  let m := fun i => (v i + d) / 2
  have he (i) : 2 * m i = v i + d := by
    have := hp i
    unfold m
    omega
  have h : 2 * (∑ i, m i) = (∑ i, v i) + 5*d := by
    rw [Finset.mul_sum]
    simp only [he, Finset.sum_add_distrib]
    simp
  obtain ⟨x,hx,hm⟩ := pic_construct m d (by omega)
  refine ⟨x,hx,?_⟩
  funext i
  rw [weight,hx,hm,he]
  ring

theorem root_vectors (z : Slot → ℤ) :
    (∃ x, degree x = 0 ∧ rul x = z) ↔ (∑ i, z i) % 2 = 0 := by
  constructor
  · rintro ⟨x,h,rfl⟩
    rw [rul_sum, h]; omega
  · exact fun h => pic_construct z 0 h

end Qdp

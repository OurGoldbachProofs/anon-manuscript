module
public import QuarticDelPezzoAndKummerBrauerManin.QdpSigned

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

abbrev Pic := ℤ × (Slot → ℤ)

def degree (x : Pic) : ℤ := 3*x.1 + ∑ i, x.2 i
def pair (x y : Pic) : ℤ := x.1*y.1 - ∑ i, x.2 i * y.2 i
def anti : Pic := (3, fun _ => -1)
def rul (x : Pic) (i : Slot) : ℤ := x.1 + x.2 i
def weight (x : Pic) (i : Slot) : ℤ := 2*rul x i - degree x

theorem anti_pair (x : Pic) : pair anti x = degree x := by
  simp [pair, anti, degree]

theorem anti_sq : pair anti anti = 4 := by norm_num [pair, anti, Fin.sum_univ_succ]

theorem rul_sum (x : Pic) : ∑ i, rul x i = 2*x.1 + degree x := by
  simp [rul, degree, Finset.sum_add_distrib]
  ring

theorem pic_coords {x y : Pic} (d : degree x = degree y) (w : weight x = weight y) :
    x = y := by
  have m : rul x = rul y := by
    funext i
    have h := congrFun w i
    unfold weight at h
    omega
  have t := rul_sum x
  rw [m, rul_sum, d] at t
  apply Prod.ext (by omega)
  funext i
  have h := congrFun m i
  unfold rul at h
  omega

theorem pic_construct (m : Slot → ℤ) (d : ℤ) (h : (∑ i, m i) % 2 = d % 2) :
    ∃ x : Pic, degree x = d ∧ rul x = m := by
  let a := ((∑ i, m i) - d) / 2
  refine ⟨(a, fun i => m i - a), ?_, ?_⟩
  · simp [degree, Finset.sum_sub_distrib]
    unfold a
    omega
  · funext i
    simp [rul]

theorem weight_parity (x : Pic) (i j : Slot) : weight x i % 2 = weight x j % 2 := by
  unfold weight
  omega

theorem weight_surj (w : Slot → ℤ) (hw : ∀ i j, w i % 2 = w j % 2) :
    ∃ x : Pic, weight x = w := by
  let c := w 0
  let m := fun i => (w i + c) / 2
  let k := (∑ i, m i) - c
  obtain ⟨x, hx, hm⟩ := pic_construct (fun i => m i + k) (c + 2*k) (by
    simp [Finset.sum_add_distrib]
    unfold k
    omega)
  refine ⟨x, ?_⟩
  funext i
  rw [weight, hx, hm]
  have := hw i 0
  change 2*(m i + k) - (c + 2*k) = w i
  unfold m c
  omega

end Qdp

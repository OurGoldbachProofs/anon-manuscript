module
public import QuarticDelPezzoAndKummerBrauerManin.QdpMetric
public import QuarticDelPezzoAndKummerBrauerManin.QdpNormRows

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

variable {G : Type} [Group G] (A : Action G)

def Sends (g : G) (x y : Pic) : Prop :=
  degree y = degree x ∧ ∀ i, weight y (A.p g i) = A.s g i * weight x i

theorem sends_exists (g : G) (x : Pic) : ∃! y, Sends A g x y := by
  let w := fun i => A.s g i * weight x i
  let v := fun j => w ((A.p g).symm j)
  have hv (i) : v (A.p g i) = w i := by simp [v]
  have hp (i) : v i % 2 = degree x % 2 := by
    obtain ⟨j,rfl⟩ := (A.p g).surjective i
    have := weight_valid x j
    rw [hv]
    unfold w
    rcases A.unit g j with h | h <;> rw [h] <;> omega
  have e : ∑ i, flip A g i * weight x i =
      2*(∑ i, flip A g i * rul x i) - (∑ i, flip A g i)*degree x := by
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold weight; ring
  have h : (∑ i, flip A g i * weight x i) % 2 = 0 := by
    have := dvd_mul_of_dvd_left (Int.dvd_iff_emod_eq_zero.mpr (total_flip A g)) (degree x)
    rw [Int.dvd_iff_emod_eq_zero] at this
    omega
  have he : ∑ i, v i = (∑ i, weight x i) - 2*(∑ i, flip A g i * weight x i) := by
    rw [← Equiv.sum_comp (A.p g) v, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hv, ← mul_assoc, twice_flip]
    unfold w; ring
  rw [weight_sum] at he
  obtain ⟨y,hy,hw⟩ := weight_construct v (degree x) hp (by omega)
  refine ⟨y,⟨hy,fun i => by rw [hw]; exact hv i⟩,?_⟩
  intro z hz
  apply pic_coords (hz.1.trans hy.symm)
  funext j
  obtain ⟨i,rfl⟩ := (A.p g).surjective j
  rw [hz.2,hw,hv]

theorem sends_pair {g : G} {x y a b : Pic} (h : Sends A g x y) (k : Sends A g a b) :
    pair y b = pair x a := by
  apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
  rw [metric, metric, h.1,k.1, ← Equiv.sum_comp (A.p g) (fun i => weight y i * weight b i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [h.2,k.2,mul_mul_mul_comm,A.square,one_mul]

theorem sends_comp {g h : G} {x y z : Pic} (hg : Sends A g y z) (hh : Sends A h x y) :
    Sends A (g*h) x z := by
  refine ⟨hg.1.trans hh.1, fun i => ?_⟩
  rw [A.perm, hg.2,hh.2,A.twist,mul_assoc]

theorem sends_anti (g : G) : Sends A g anti anti := by
  refine ⟨rfl,fun i => ?_⟩
  norm_num [weight, rul, degree, anti, Fin.sum_univ_five]

end Qdp

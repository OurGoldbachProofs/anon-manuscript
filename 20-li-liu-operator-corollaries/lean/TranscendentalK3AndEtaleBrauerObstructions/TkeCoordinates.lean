import TranscendentalK3AndEtaleBrauerObstructions.TkeEvenLabels
import TranscendentalK3AndEtaleBrauerObstructions.TkeOddLabels

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TranscendentalK3AndEtaleBrauerObstructions
namespace Pencil
open Family

variable {F : Type*} [Field F] [CharZero F] {c r M u v x y z : F}

def weights (c r M u v x y z : F) : Fin 5 → F :=
  ![M*y^2, M*z^2,-2*x^2,(1/2+(1+c)*r/8)*(u+r*v)^2,(1/2-(1+c)*r/8)*(u-r*v)^2]

theorem active (hr : r^2=2) (hc : c=3 ∨ c= -2) (hm : M ≠ 0)
    (nz : Surface.Nonzero u v x y z) : ∃ i, weights c r M u v x y z i ≠ 0 := by
  by_contra! h
  have hy : y=0 := by simpa [weights,hm] using h 0
  have hz : z=0 := by simpa [weights,hm] using h 1
  have hx : x=0 := by simpa [weights] using h 2
  have h1 : (1/2+(1+c)*r/8)*(1/2-(1+c)*r/8) ≠ 0 := by
    rw [← sq_sub_sq,div_pow,div_pow,mul_pow,hr]
    rcases hc with rfl|rfl <;> norm_num
  obtain ⟨p,q⟩ := mul_ne_zero_iff.mp h1
  have a : u+r*v = 0 := by simpa using (mul_eq_zero.mp (show (1/2+(1+c)*r/8)*(u+r*v)^2=0 from h 3)).resolve_left p
  have b : u-r*v = 0 := by simpa using (mul_eq_zero.mp (show (1/2-(1+c)*r/8)*(u-r*v)^2=0 from h 4)).resolve_left q
  have hn : r ≠ 0 := by rintro rfl; norm_num at hr
  exact nz ⟨by linear_combination (a+b)/2,
    (mul_eq_zero.mp (show r*v=0 by linear_combination (a-b)/2)).resolve_left hn,hx,hy,hz⟩

set_option maxHeartbeats 3500000 in
theorem moments (hr : r^2=2) (hc : c=3 ∨ c= -2) (M u v x y z : F) :
    let L := labels c r
    let W := weights c r M u v x y z
    (∑ i, W i) = first M u v x y + second c M u v x z ∧
    (∑ i, L i * W i) = second c M u v x z ∧
    (∑ i, (L i ^ 2 + 1) * W i) = third c M u v x y z := by
  have f : r^4=4 := by rw [show 4=2*2 by rfl,pow_mul,hr]; norm_num
  dsimp only
  rcases hc with rfl|rfl
  · rw [simplifyOdd hr]
    norm_num [weights,Fin.sum_univ_succ,third,first,second]
    refine ⟨?_,?_,?_⟩ <;> ring_nf <;> simp only [hr,f] <;> ring
  · rw [simplifyEven hr]
    norm_num [weights,Fin.sum_univ_succ,third,first,second]
    refine ⟨?_,?_,?_⟩ <;> ring_nf <;> simp only [hr,f] <;> ring

theorem diagonal (hr : r^2=2) (hc : c=3 ∨ c= -2) (M u v x y z s t : F) :
    let L := labels c r
    let W := weights c r M u v x y z
    Equations c M s t u v x y z ↔
      (∑ i, A s t (L i)*W i) = 0 ∧ (∑ i, B s t (L i)*W i) = 0 := by
  intro L W
  obtain ⟨a,b,d⟩ := moments hr hc M u v x y z
  have h : (∑ i, A s t (L i)*W i) = s*(∑ i, W i)+t*(∑ i, L i*W i) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by unfold A; ring)
  have k : (∑ i, B s t (L i)*W i) = s*(∑ i, L i*W i)+t*(∑ i, (L i^2+1)*W i) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by unfold B A; ring)
  rw [h,k]
  unfold L W
  rw [a,b,d]
  rfl

end Pencil
end TranscendentalK3AndEtaleBrauerObstructions

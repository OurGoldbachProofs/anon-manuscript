import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TranscendentalK3AndEtaleBrauerObstructions
namespace Pencil
variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] {L W : ι → F}
variable {s t l m : F}

def A (s t a : F) := s+t*a
def B (s t a : F) := a*A s t a+t

theorem minor (s t a b : F) :
    A s t a*B s t b-A s t b*B s t a =
    (b-a)*(A s t a*A s t b-t^2) := by
  unfold B A
  ring

structure Critical (L W : ι → F) (s t l m : F) : Prop where
  base : s ≠ 0 ∨ t ≠ 0
  normal : l ≠ 0 ∨ m ≠ 0
  point : ∃ i, W i ≠ 0
  first : ∑ i, A s t (L i)*W i = 0
  second : ∑ i, B s t (L i)*W i = 0
  grad : ∀ i, W i ≠ 0 → l*A s t (L i)+m*B s t (L i)=0

theorem Critical.pair (h : Critical L W s t l m) :
    ∃ i j, i ≠ j ∧ W i ≠ 0 ∧ W j ≠ 0 := by
  classical
  obtain ⟨i,hi⟩ := h.point
  by_contra! no
  have zero (j : ι) (ne : j ≠ i) : W j = 0 := no i j ne.symm hi
  have p := h.first
  have q := h.second
  rw [Finset.sum_eq_single i (fun j _ g => by rw [zero j g,mul_zero]) (by simp)] at p q
  have u := (mul_eq_zero.mp p).resolve_right hi
  have v := (mul_eq_zero.mp q).resolve_right hi
  rw [B,u,mul_zero,zero_add] at v
  rw [A,v,zero_mul,add_zero] at u
  exact h.base.elim (· u) (· v)

theorem Critical.collision (h : Critical L W s t l m) (inj : Function.Injective L)
    {i j : ι} (ne : i ≠ j) (hi : W i ≠ 0) (hj : W j ≠ 0) :
    A s t (L i)*A s t (L j) = t^2 := by
  have z : A s t (L i)*B s t (L j)-A s t (L j)*B s t (L i) = 0 := by
    rcases h.normal with a|b
    · apply (mul_eq_zero.mp (show l*_ = (0:F) from ?_)).resolve_left a
      linear_combination B s t (L j)*h.grad i hi - B s t (L i)*h.grad j hj
    · apply (mul_eq_zero.mp (show m*_ = (0:F) from ?_)).resolve_left b
      linear_combination A s t (L i)*h.grad j hj - A s t (L j)*h.grad i hi
  rw [minor] at z
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr (inj.ne ne.symm)))

theorem Critical.finite (h : Critical L W s t l m) (inj : Function.Injective L) : t ≠ 0 := by
  obtain ⟨i,j,ne,hi,hj⟩ := h.pair
  have c := h.collision inj ne hi hj
  intro e
  have hs := h.base.resolve_right (not_not.mpr e)
  simp [A,e,hs] at c

theorem twoTerms {i j : ι} (ne : i ≠ j) (zero : ∀ k, k ≠ i → k ≠ j → W k = 0)
    (v : ι → F) : ∑ k, v k * W k = v i * W i + v j * W j := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  congr 1
  apply Finset.sum_eq_single j
  · intro k hk ek
    rw [zero k (Finset.mem_erase.mp hk).1 ek,mul_zero]
  · simp [ne.symm]

theorem Critical.transverse (h : Critical L W s 1 l m) (inj : Function.Injective L)
    (sep : ∀ i j, i ≠ j → (L i-L j)^2+4 ≠ 0) :
    ∑ i, (l+m*L i)*W i ≠ 0 := by
  obtain ⟨i,j,ne,hi,hj⟩ := h.pair
  have c := h.collision inj ne hi hj
  rw [one_pow] at c
  let u := A s 1 (L i)
  let v := A s 1 (L j)
  change u*v=1 at c
  have hu : u ≠ 0 := left_ne_zero_of_mul (c.trans_ne one_ne_zero)
  have zero (k : ι) (ki : k ≠ i) (kj : k ≠ j) : W k = 0 := by
    by_contra hk
    have d := h.collision inj ki.symm hi hk
    rw [one_pow] at d
    replace d := d.trans c.symm
    have g := mul_left_cancel₀ hu d
    simp [v,A] at g
    exact kj (inj g)
  have gi : (l+m*L i)*u = -m := by
    unfold u
    have e := h.grad i hi
    rw [B] at e
    linear_combination e
  have gj : (l+m*L j)*v = -m := by
    unfold v
    have e := h.grad j hj
    rw [B] at e
    linear_combination e
  have hm : m ≠ 0 := by
    intro e
    simp [e,hu,h.normal.resolve_right (not_not.mpr e)] at gi
  have neg : u+v ≠ 0 := by
    intro e
    apply sep i j ne
    have d : L i-L j = u-v := by unfold u v A; ring
    rw [d]
    linear_combination (u+v)*e-4*c
  have diff : u-v ≠ 0 := by simpa [u,v,A,sub_eq_zero] using inj.ne ne
  have a := h.first
  rw [twoTerms ne zero (fun k => A s 1 (L k))] at a
  intro b
  rw [twoTerms ne zero (fun k => l+m*L k)] at b
  change u*W i+v*W j = 0 at a
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero hm diff) neg) hi
  linear_combination (m*u)*a + (u*v^2)*b - (v^2*W i)*gi - (u*v*W j)*gj

end Pencil
end TranscendentalK3AndEtaleBrauerObstructions

import ExactOddAsymptotic.UniversalBreach.Bounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExactOddAsymptotic.UniversalBreach

def Miss (u v a : ℚ) : Prop :=
  (a ≤ 1-u-v ∨ (u+v)/3 ≤ a) ∧
  (a ≤ 2-u-3*v ∨ u+v-1/2 ≤ a)

theorem upper_witness {u v : ℚ} (h : Rem u v)
    (hu : 3 ≤ u+6*v) (hw : 14*u+8*v ≤ 9) :
    let b := (u+v)/3
    let x := (1-u-b)/2
    1-2*v ≤ x ∧ x ≤ 1-u-v ∧ b ≤ (1-v)/2 ∧
    (7*v-3)/4 < x ∧ 3*v-1 ≤ 2*x ∧ 3*v-1 ≤ u ∧
    Miss u v x ∧ Miss u v b ∧ Miss u v (2*x) ∧ Miss u v (b+x) := by
  rcases h with ⟨h₁,h₂,h₃,h₄⟩
  dsimp [Miss]
  refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,
    ⟨Or.inl ?_,Or.inl ?_⟩,⟨Or.inr ?_,Or.inl ?_⟩,
    ⟨Or.inr ?_,Or.inr ?_⟩,⟨Or.inr ?_,Or.inr ?_⟩⟩ <;> linarith

theorem lower_witness {u v : ℚ} (h : Rem u v) (hs : u+6*v ≤ 3) :
    Miss u v ((1-u)/2) ∧ Miss u v ((1-u)/4) ∧ Miss u v (3*(1-u)/4) ∧
    3*v-1 ≤ (1-u)/2 ∧ (7*v-3)/4 < (1-u)/4 := by
  rcases h with ⟨h₁,h₂,h₃,h₄⟩
  refine ⟨⟨Or.inr ?_,Or.inl ?_⟩,⟨Or.inl ?_,Or.inl ?_⟩,
    ⟨Or.inr ?_,Or.inr ?_⟩,?_,?_⟩ <;> linarith

theorem lower_minima {u v : ℚ} (h : Rem u v) :
    1-2*u ≤ (1-v)/2 ∧ 1-2*v ≤ (1-u)/2 ∧
    (3/7 ≤ v → 1-2*v ≤ (1-u)/4) := by
  rcases h with ⟨h₁,h₂,h₃,h₄⟩
  exact ⟨by linarith,by linarith,fun _ => by linarith⟩

theorem swapped {u v : ℚ} (h : Rem u v) :
    (1-v)/2 ≤ 2-v-3*u ∧ (u+v)/3 ≤ (1-v)/2 ∧
    1/2 ≤ (1-v)/2+(1-u)/2 := by
  rcases h with ⟨_,a,_,b⟩
  exact ⟨by linarith,by linarith,by linarith⟩

theorem fourth_disjoint {u v a : ℚ} (h : Rem u v) (ha : 0 ≤ a)
    (hx : a ≤ 2-u-3*v ∨ u+v-1/2 ≤ a) :
    tau a (1-u-v) (1-v) 0 ≤ cost a (1-u-v) (1-u) := by
  have hc : 0 ≤ cost a (1-u-v) (1-u) := by
    unfold cost
    linarith [h.2.1,h.2.2.2]
  apply le_of_not_gt
  rw [reflection_gap hc]
  rintro ⟨_,hp,hq⟩
  rcases hx with hh|hh <;> linarith

theorem kl_needs_short_slot {d g z : ℚ}
    (a : 3*d+z-2+2*g<0) (b : 2*d-1-z/2+g<0) :
    g < (4-7*d)/4 := by linarith

theorem parity_dual :
    (2:ℚ)*1*1=2 ∧ (-200:ℚ)+200=0 ∧ (6:ℚ)+(-6)=0 ∧
    14*(77:ℚ)+8*89 < 9*200 ∧ 5*(88:ℚ)-3*77>200 ∧
    2*(77:ℚ)+5*89<600 ∧ 48+2*(76:ℚ)=200 := by norm_num

theorem raw_flat_failure :
    (7-1:ℤ)^4-(7-1:ℤ)^2=1260 ∧ (1260:ℤ)^2>64*7^5 ∧
    (81:ℤ)*80-1=6479 ∧ (6479:ℤ)^2>64*81^3 := by norm_num

theorem matched_gap (Q : ℤ) :
    Q*(Q*(Q-1)-1)-Q*(-Q-1)=Q^3 := by ring

theorem cubic (s : ℚ) :
    4*(6*s^2+1)^3-108*(2*s^3+s)^2=4*(6*s^2-1)^2*(3*s^2+1) := by ring

theorem orbit_cancellation :
    (1:ℤ)-1=0 ∧ (1:ℤ)-3+2=0 ∧ (1:ℤ)-6+3+8-6=0 ∧
    (1:ℤ)+3+2=6 ∧ (1:ℤ)+1=2 := by norm_num

theorem parseval_atom (q H n : ℕ) (hq : 1 ≤ q) :
    (q^H-1)*n+n=q^H*n := by
  have hp : 1 ≤ q^H := one_le_pow₀ hq
  rw [← Nat.succ_mul, Nat.succ_eq_add_one,Nat.sub_add_cancel hp]

theorem walsh_entry (x y : ℚ) (hx : x^2=1) (hy : y^2=1) :
    y*(x*y)*x=1 := by
  calc
    _ = x^2*y^2 := by ring
    _ = 1 := by rw [hx,hy,mul_one]

theorem uniform_window_gap : (18:ℚ)-35/2=1/2 := by norm_num

def diff₂ (f : Bool → Bool → ℚ) : ℚ :=
  f false false - f true false - f false true + f true true

def diff₃ (f : Bool → Bool → Bool → ℚ) : ℚ :=
  diff₂ (f false) - diff₂ (f true)

theorem missing_two (f : Bool → Bool → ℚ)
    (h : (∀ y, f false y = f true y) ∨ (∀ x, f x false = f x true)) :
    diff₂ f = 0 := by
  unfold diff₂
  rcases h with h|h <;> rw [h false,h true] <;> ring

theorem missing_three (f : Bool → Bool → Bool → ℚ)
    (h : (∀ y z, f false y z = f true y z) ∨
      (∀ x z, f x false z = f x true z) ∨ (∀ x y, f x y false = f x y true)) :
    diff₃ f = 0 := by
  unfold diff₃
  rcases h with h|h|h
  · rw [show f false = f true from funext fun y => funext (h y),sub_self]
  · rw [missing_two _ (.inl (h false)),missing_two _ (.inl (h true)),sub_self]
  · rw [missing_two _ (.inr (h false)),missing_two _ (.inr (h true)),sub_self]

theorem isolated_signal :
    let f := fun a b : Bool => if a || b then (0 : ℚ) else 2
    let g := fun a b c : Bool => if a || b || c then (0 : ℚ) else -6
    diff₂ f * diff₂ f = 4 ∧ diff₂ f * diff₃ g = -12 := by
  norm_num [diff₂,diff₃]

theorem upper_mark_separated {u v : ℚ} (h : Rem u v) (hu : 1/3 < u) :
    1/2 < u+(1-u-(u+v)/3)/2 ∧
    1/2 < u+(1-u)/4 := by
  rcases h with ⟨_,_,h₃,h₄⟩
  constructor <;> linarith

end ExactOddAsymptotic.UniversalBreach

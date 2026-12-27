import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectivePCFAndArborealGalois.BinaryPortraits

/-- A root permutation and two sections, indexed by the incoming edge. -/
@[ext] structure Fork (G : Type) where
  flip : ℤˣ
  part : ℤˣ → G

variable {G : Type} [Group G]

instance : Group (Fork G) where
  one := ⟨1, fun _ => 1⟩
  mul u v := ⟨u.flip * v.flip, fun i => u.part (v.flip*i) * v.part i⟩
  inv u := ⟨u.flip⁻¹, fun i => (u.part (u.flip⁻¹*i))⁻¹⟩
  mul_assoc a b c := by
    apply Fork.ext (mul_assoc _ _ _)
    funext i
    change a.part (b.flip*(c.flip*i)) * b.part (c.flip*i) * c.part i =
      a.part (b.flip*c.flip*i) * (b.part (c.flip*i) * c.part i)
    rw [mul_assoc, mul_assoc]
  one_mul a := by
    apply Fork.ext (one_mul _)
    exact funext fun i => one_mul (a.part i)
  mul_one a := by
    apply Fork.ext (mul_one _)
    funext i
    change a.part (1*i) * 1 = a.part i
    rw [one_mul, mul_one]
  inv_mul_cancel a := by
    apply Fork.ext (inv_mul_cancel _)
    funext i
    change (a.part (a.flip⁻¹*(a.flip*i)))⁻¹ * a.part i = 1
    rw [inv_mul_cancel_left, inv_mul_cancel]

theorem mul_flip (u v : Fork G) : (u*v).flip = u.flip * v.flip := rfl

theorem mul_part (u v : Fork G) (i : ℤˣ) :
    (u*v).part i = u.part (v.flip*i) * v.part i := rfl

def splitEquiv (A : Type) : Fork A ≃ ℤˣ × A × A where
  toFun u := (u.flip, u.part 1, u.part (-1))
  invFun p := ⟨p.1, fun i => if i = 1 then p.2.1 else p.2.2⟩
  left_inv u := by
    refine Fork.ext rfl ?_
    funext i
    rcases Int.units_eq_one_or i with rfl | rfl <;> simp
  right_inv p := by simp

instance {A : Type} [Finite A] : Finite (Fork A) :=
  Finite.of_equiv _ (splitEquiv A).symm

structure Stage where
  carrier : Type
  [grp : Group carrier]
  [fin : Finite carrier]

attribute [instance] Stage.grp Stage.fin

def stage : ℕ → Stage
  | 0 => {carrier := Unit}
  | n+1 => {carrier := Fork (stage n).carrier}

abbrev W (n : ℕ) := (stage n).carrier

def wreath (n : ℕ) : W (n+1) ≃* Fork (W n) := MulEquiv.refl _

theorem card_fork (A : Type) [Finite A] :
    Nat.card (Fork A) = 2 * (Nat.card A * Nat.card A) := by
  rw [Nat.card_congr (splitEquiv A), Nat.card_prod, Nat.card_prod]
  rw [Nat.card_eq_fintype_card (α := ℤˣ), Fintype.card_units_int]

theorem order (n : ℕ) : Nat.card (W n) = 2^(2^n - 1) := by
  induction n with
  | zero =>
    change Nat.card Unit = _
    simp
  | succ n ih =>
    rw [Nat.card_congr (wreath n).toEquiv, card_fork, ih, ← pow_add,
      ← pow_succ', pow_succ (2:ℕ) n]
    congr 1
    have : 0 < (2:ℕ)^n := by positivity
    omega

def Leaf : ℕ → Type
  | 0 => PUnit
  | n+1 => ℤˣ × Leaf n

def move : (n : ℕ) → W n → Leaf n → Leaf n
  | 0, _, v => v
  | n+1, w, v =>
    let p : ℤˣ × Leaf n := v
    let u := wreath n w
    (u.flip*p.1, move n (u.part p.1) p.2)

theorem move_one (n : ℕ) (v : Leaf n) : move n 1 v = v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ℤˣ × Leaf n at v
    rcases v with ⟨i, v⟩
    change (1*i, move n 1 v) = (i, v)
    rw [one_mul, ih]

theorem move_mul (n : ℕ) (w z : W n) (v : Leaf n) :
    move n (w*z) v = move n w (move n z v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ℤˣ × Leaf n at v
    rcases v with ⟨i, v⟩
    let a := wreath n w
    let b := wreath n z
    change (a.flip*b.flip*i, move n (a.part (b.flip*i)*b.part i) v) =
      (a.flip*(b.flip*i), move n (a.part (b.flip*i)) (move n (b.part i) v))
    rw [mul_assoc, ih]

theorem leaf_exists (n : ℕ) : Nonempty (Leaf n) := by
  induction n with
  | zero => exact ⟨PUnit.unit⟩
  | succ n ih => exact ⟨(1, Classical.choice ih)⟩

theorem faithful (n : ℕ) (u v : W n) (h : ∀ i, move n u i = move n v i) : u = v := by
  induction n with
  | zero => exact Subsingleton.elim (α := Unit) _ _
  | succ n ih =>
    apply (wreath n).injective
    have e (i : ℤˣ) (x : Leaf n) :
        ((wreath n u).flip*i, move n ((wreath n u).part i) x) =
        ((wreath n v).flip*i, move n ((wreath n v).part i) x) := h (i,x)
    apply Fork.ext
    · simpa using congrArg Prod.fst (e 1 (Classical.choice (leaf_exists n)))
    · exact funext fun i => ih _ _ fun x => congrArg Prod.snd (e i x)

end EffectivePCFAndArborealGalois.BinaryPortraits

#print axioms EffectivePCFAndArborealGalois.BinaryPortraits.mul_flip
#print axioms EffectivePCFAndArborealGalois.BinaryPortraits.mul_part
#print axioms EffectivePCFAndArborealGalois.BinaryPortraits.card_fork
#print axioms EffectivePCFAndArborealGalois.BinaryPortraits.order
#print axioms EffectivePCFAndArborealGalois.BinaryPortraits.move_one
#print axioms EffectivePCFAndArborealGalois.BinaryPortraits.move_mul
#print axioms EffectivePCFAndArborealGalois.BinaryPortraits.leaf_exists
#print axioms EffectivePCFAndArborealGalois.BinaryPortraits.faithful

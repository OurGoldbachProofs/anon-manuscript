module
public import QuarticAndSexticTwistsMordell.QstInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

abbrev Trio := ℤ × ℤ × ℤ

def uStep (w : Trio) : Trio :=
  (-w.1 - 4*w.2.1 - 4*w.2.2, -w.2.1 - 2*w.2.2, w.1 + w.2.1 - w.2.2)

def vStep (w : Trio) : Trio :=
  (3*w.1 - 8*w.2.1 + 4*w.2.2, -2*w.1 + 5*w.2.1 - 2*w.2.2, w.1 - 3*w.2.1 + w.2.2)

def cubicNorm (w : Trio) : ℤ :=
  let a := w.1
  let b := w.2.1
  let c := w.2.2
  a^3 - 3*a*b^2 + 12*a*b*c + 6*a*c^2 - 10*b^3 - 12*b^2*c - 12*b*c^2 + 8*c^3

def inOrbit (w s : Trio) : Prop := ∃ i j : ℕ, uStep^[i] w = uStep^[j] s

lemma vuStep (w : Trio) : vStep (uStep w) = w := by
  ext <;> simp [uStep, vStep] <;> ring

lemma uvStep (w : Trio) : uStep (vStep w) = w := by
  ext <;> simp [uStep, vStep] <;> ring

lemma orbit_refl (w : Trio) : inOrbit w w := ⟨0, 0, rfl⟩

lemma orbit_u {w s : Trio} (h : inOrbit (uStep w) s) : inOrbit w s := by
  obtain ⟨i,j,h⟩ := h
  exact ⟨i+1,j,h⟩

lemma orbit_v {w s : Trio} (h : inOrbit (vStep w) s) : inOrbit w s := by
  obtain ⟨i,j,h⟩ := h
  refine ⟨i,j+1,?_⟩
  rw [Function.iterate_succ_apply', ← h, ← Function.iterate_succ_apply' uStep i (vStep w),
    Function.iterate_succ_apply, uvStep]

lemma orbit_trans {w t s : Trio} (hw : inOrbit w t) (ht : inOrbit t s) : inOrbit w s := by
  obtain ⟨i,j,h⟩ := hw
  obtain ⟨m,n,e⟩ := ht
  refine ⟨m+i,j+n,?_⟩
  rw [Function.iterate_add_apply, h, ← Function.iterate_add_apply, Nat.add_comm,
    Function.iterate_add_apply, e, Function.iterate_add_apply]

def tLinear (f : Trio → Trio) : Prop := ∀ (a b : Trio) (n : ℤ), f (a + n • b) = f a + n • f b

lemma tLinear.iter {f : Trio → Trio} (h : tLinear f) (k : ℕ) : tLinear f^[k] := by
  intro a b n
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, h _ _ _]

lemma uLinear : tLinear uStep := by
  intro a b n
  ext <;> simp [uStep] <;> ring

def tNear (f : Trio → Trio) (d : ℤ) : Prop := ∀ a, ∃ b, f a = a + d • b

lemma tNear.iter {f : Trio → Trio} {d : ℤ} (h : tNear f d) (k : ℕ) : tNear f^[k] d := by
  intro x
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := h (f^[k] x)
    exact ⟨a+b, by rw [Function.iterate_succ_apply',hb,ha,smul_add,add_assoc]⟩

def zeroAccept (w : Trio) : Prop :=
  w = (1,-1,0) ∨ w = (3,1,0) ∨ w = (81,31,0) ∨ w = (2,0,0) ∨ w = (-2,-1,0)

instance (w : Trio) : Decidable (zeroAccept w) := by unfold zeroAccept; infer_instance

end QuarticAndSexticTwistsMordell

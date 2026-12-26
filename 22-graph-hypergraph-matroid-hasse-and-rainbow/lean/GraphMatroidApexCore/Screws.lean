import GraphMatroidApexCore.Characters

namespace GraphMatroidApex
open Function Subgroup MulAction
noncomputable section
variable {G Q A : Type*} [Group G] [Group Q] {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

variable {C : Cover p G Q} {S : Support Q} [AddCommGroup A]
variable (D : Characters p Q A)
def twist (C : Cover p G Q) (D : Characters p Q A) (l : A) (a b : G) :=
  ((bump C (D.ev l)).trans (Equiv.mulLeft a)).trans (Equiv.mulRight b)

theorem twistVal (l : A) (a b x : G) : twist C D l a b x = C.z (D.ev l (C.π x)) * (a*x*b) := by
  simp [twist,bump,mul_assoc,(C.central _ a).symm.left_comm]

theorem appliedπ (l : A) (a b x : G) : C.π (twist C D l a b x) = C.π a*C.π x*C.π b := by
  simp [twistVal,C.kill]

theorem applyMul (l : A) (a b x y : G) :
    twist C D l a 1 x * twist C D l 1 b y = twist C D l a b (x*y) := by
  simp only [twistVal,map_mul,D.prod,C.add,mul_one,one_mul]
  rw [mul_assoc,(C.central (D.ev l (C.π y)) (a*x)).symm.left_comm]
  simp [mul_assoc]

theorem twice (i j : A) (a b u v x : G) :
    twist C D i a b (twist C D j u v x) =
    twist C D (i+j) (C.z (D.ev i (C.π u)+D.ev i (C.π v))*(a*u)) (v*b) x := by
  rw [twistVal,appliedπ,twistVal,twistVal,D.sum,D.prod,D.prod]
  have e : D.ev i (C.π u)+D.ev i (C.π x)+D.ev i (C.π v) =
      D.ev i (C.π x)+(D.ev i (C.π u)+D.ev i (C.π v)) := by abel
  rw [e,C.add,C.add (D.ev i (C.π x)) (D.ev j (C.π x))]
  simp only [mul_assoc]
  rw [(C.central (D.ev j (C.π x)) a).symm.left_comm,
    (C.central (D.ev j (C.π x)) _).symm.left_comm]

def changeMap (C : Cover p G Q) (D : Characters p Q A) (l : A) (a b : G)
    (f : Maps G) : Maps G :=
  carry (twist C D l a 1) (twist C D l 1 b) f (by
    intro x y h
    rw [applyMul,applyMul] at h
    exact f.property.2 ((twist _ _ _ _ _).injective h))

theorem changeVal (l : A) (a b x : G) (f : Maps G) :
    (changeMap C D l a b f).val (twist C D l a 1 x) = twist C D l 1 b (f.val x) :=
  carried _ _ _ _ _

attribute [local instance] turns
theorem changeMem (l : A) (a b : G) (f : Bundle C S) :
    O (traceOf C (changeMap C D l a b f.val)) = O S := by
  let g : Tri Q := (C.π a,1,(C.π b)⁻¹)
  have e : traceOf C (changeMap C D l a b f.val) = g • traceOf C f.val := by
    change _ = moved g _
    funext x y
    apply propext
    constructor
    · rintro ⟨t,rfl,rfl⟩
      obtain ⟨u,rfl⟩ := (twist C D l a 1).surjective t
      rw [changeVal]
      exact ⟨u,by simp [g,appliedπ],by simp [g,appliedπ]⟩
    · rintro ⟨u,hu,hv⟩
      exact ⟨twist C D l a 1 u,by simp [g,appliedπ,hu],by rw [changeVal]; simp [g,appliedπ,hv]⟩
  rw [e]
  exact (orbit_smul g (traceOf C f.val)).trans f.property

def Fixed (C : Cover p G Q) (D : Characters p Q A) (f : Maps G) (l : A) (a b : G) :=
  ∀ x, f.val (twist C D l a 1 x) = twist C D l 1 b (f.val x)

theorem iterate (hp : 3 ≤ p) (f : Maps G) (l : A) (a b : G)
    (h : Fixed C D f l a b) (x : G) : f.val (a^p*x) = f.val x*b^p := by
  let u (n : ℕ) (x c : G) := n * D.ev l (C.π x) + (n.choose 2 : K)*D.ev l (C.π c)
  have us (n : ℕ) (t x c : G) (e : D.ev l (C.π t) = n*D.ev l (C.π c) + D.ev l (C.π x)) :
      D.ev l (C.π t) + u n x c = u (n+1) x c := by
    simp [u,Nat.choose_succ_succ,e]; ring
  have pw (t : G) (n : ℕ) : D.ev l (C.π (t^n)) = n * D.ev l (C.π t) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,map_mul,D.prod,ih,Nat.cast_succ,add_mul,one_mul]
  have e (n : ℕ) : f.val (C.z (u n x a)*(a^n*x)) = C.z (u n (f.val x) b)*(f.val x*b^n) := by
    induction n with
    | zero => simp [u,C.zero]
    | succ n ih =>
      have w := h (C.z (u n x a)*(a^n*x))
      rw [ih,twistVal,twistVal,mul_one,one_mul,
        (C.central _ a).symm.left_comm,← mul_assoc (C.z _) (C.z _),← C.add] at w
      rw [us n _ x a (by simp only [map_mul,C.kill,one_mul,D.prod,pw]),
        mul_assoc (C.z _) (f.val x*b^n),← mul_assoc (C.z _) (C.z _),← C.add,
        us n _ (f.val x) b (by simp only [map_mul,C.kill,one_mul,D.prod,pw];rw [add_comm])] at w
      simpa only [pow_succ' a,pow_succ b,mul_assoc] using w
  have hz (x c : G) : u p x c = 0 := by
    obtain ⟨k,hk⟩ := (Fact.out : p.Prime).dvd_choose_self (by decide : 2 ≠ 0) hp
    simp [u,hk]
  simpa only [hz,C.zero,one_mul] using e p

end
end GraphMatroidApex

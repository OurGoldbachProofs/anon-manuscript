module
public import QuarticAndSexticTwistsMordell.QstNormSeventeen

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

def uReps17 (q t : ℤ) : Prop := (q=1 ∧ t=0) ∨ (q=3 ∧ t=2) ∨ (q= -5 ∧ t=2)

lemma u17small {q t : ℤ} (h : n17 q t = 1 ∨ n17 q t = -1) (hs : |t| ≤ 5) :
    uReps17 q t ∨ uReps17 (-q) (-t) := by
  have h₁ : (2*q+t)^2 ≤ 17*t^2+4 := by unfold n17 at h; rcases h with h|h <;> nlinarith
  rw [abs_le] at hs
  have hh : (2*q+t)^2 ≤ 429 := by nlinarith
  have hq : -13 ≤ q ∧ q ≤ 13 := by
    have ht : -21 ≤ 2*q+t ∧ 2*q+t ≤ 21 := by constructor <;> nlinarith
    omega
  have hf : ∀ a : Fin 27, ∀ b : Fin 11, let r : ℤ := a.val-13; let s : ℤ := b.val-5
      (n17 r s = 1 ∨ n17 r s = -1) → uReps17 r s ∨ uReps17 (-r) (-s) := by
    unfold uReps17
    decide +kernel
  have he := hf ⟨(q+13).toNat,by omega⟩ ⟨(t+5).toNat,by omega⟩
  dsimp only at he
  rw [show ((q+13).toNat:ℤ)-13 = q by omega,show ((t+5).toNat:ℤ)-5 = t by omega] at he
  exact he h

lemma u17shorter {q t : ℤ} (h : n17 q t = 1 ∨ n17 q t = -1) (hs : 5 < |t|) :
    (130*q + 333*t).natAbs < t.natAbs ∨ (130*q - 203*t).natAbs < t.natAbs := by
  have hl : 267*|t| < 65*|2*q+t| := by
    unfold n17 at h
    rcases h with h|h <;> nlinarith [sq_abs t, sq_abs (2*q+t), abs_nonneg (2*q+t),
      show 6 ≤ |t| by omega]
  have hu : 65*|2*q+t| < 269*|t| := by
    unfold n17 at h
    rcases h with h|h <;> nlinarith [sq_abs t, sq_abs (2*q+t), abs_nonneg (2*q+t),
      show 6 ≤ |t| by omega]
  rw [← Int.natCast_natAbs, ← Int.natCast_natAbs] at hl hu
  omega

lemma u17reduce (q t a b : ℤ) (h : n17 q t = 1 ∨ n17 q t = -1) :
    ∃ Q R A B : ℤ, uReps17 Q R ∧ re17 q t a b = re17 Q R A B ∧ im17 q t a b = im17 Q R A B := by
  induction t using (measure Int.natAbs).wf.induction generalizing q a b with
  | h t ih =>
    by_cases hs : |t| ≤ 5
    · rcases u17small h hs with hu|hu
      · exact ⟨q,t,a,b,hu,rfl,rfl⟩
      · refine ⟨-q,-t,-a,-b,hu,?_,?_⟩ <;> simp only [re17,im17,u17,v17] <;> ring
    rcases u17shorter h (lt_of_not_ge hs) with hl|hl
    · have hn : n17 (203*q+520*t) (130*q+333*t) = -n17 q t := by unfold n17;ring
      obtain ⟨Q,R,A,B,hu,hr,hi⟩ := ih _ hl (203*q+520*t) (-5*a+8*b) (2*a-3*b)
        (by rw [hn];omega)
      refine ⟨Q,R,A,B,hu,?_,?_⟩
      · rw [← hr];unfold re17 u17 v17;ring
      · rw [← hi];unfold im17 u17 v17;ring
    · have hn : n17 (-333*q+520*t) (130*q-203*t) = -n17 q t := by unfold n17;ring
      obtain ⟨Q,R,A,B,hu,hr,hi⟩ := ih _ hl (-333*q+520*t) (3*a+8*b) (2*a+5*b)
        (by rw [hn];omega)
      refine ⟨Q,R,A,B,hu,?_,?_⟩
      · rw [← hr];unfold re17 u17 v17;ring
      · rw [← hi];unfold im17 u17 v17;ring

lemma unit17 {x Y Z : ℤ} (hx : x ≠ 0) (he : n17 Y Z = x^3) (ho : IsCoprime x Z) :
    ∃ q t a b : ℤ, uReps17 q t ∧ Y = re17 q t a b ∧ Z = im17 q t a b ∧ x = n17 q t*n17 a b := by
  obtain ⟨q,t,a,b,h,hr,hi⟩ := n17factor hx he ho
  obtain ⟨Q,R,A,B,hu,hs,ht⟩ := u17reduce q t a b h
  rw [hs] at hr
  rw [ht] at hi
  refine ⟨Q,R,A,B,hu,hr,hi,(show Odd 3 by decide).strictMono_pow.injective ?_⟩
  rw [← he,hr,hi,n17cube,mul_pow]
  have hn : n17 Q R ^3 = n17 Q R := by
    rcases hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  rw [hn]

end QuarticAndSexticTwistsMordell

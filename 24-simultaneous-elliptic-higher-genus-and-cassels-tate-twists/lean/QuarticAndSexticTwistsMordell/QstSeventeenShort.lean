module
public import QuarticAndSexticTwistsMordell.QstSeventeenOrbit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

def cShort (w : Trio) : Prop := w = (1,0,0) ∨ w = (0,1,0) ∨ w = (0,0,1)

def cSmallTest (T S : ℤ) : Prop :=
  ∀ i j : Fin 15, ∀ k : Fin 3,
    let w : Trio := ((i.val:ℤ)-7,(j.val:ℤ)-7,(k.val:ℤ)-1)
    cNorm T S w = 1 → cShort w

instance (T S : ℤ) : Decidable (cSmallTest T S) := by unfold cSmallTest cShort; infer_instance

def cLow (T S : ℤ) (x : ℝ) : Prop :=
  ∀ w : Trio, (w.1:ℝ)^2/2 + (w.2.1:ℝ)^2/2 + 8*(w.2.2:ℝ)^2 ≤ cHeight T S x w

lemma cOrbits {x : ℝ} {T S : ℤ} (h : x^3-T*x^2+S*x-1=0)
    (hl : 1/40 ≤ x) (hu : x ≤ 1/8) (low : cLow T S x) (test : cSmallTest T S)
    (w : Trio) (hn : cNorm T S w = 1) : cOrbit T S w := by
  have hp (v : Trio) : 0 ≤ cHeight T S x v := le_trans (by positivity) (low v)
  induction w using (measure (fun v : Trio => ⌊cHeight T S x v⌋₊)).wf.induction with
  | h w ih =>
    by_cases small : cHeight T S x w ≤ 26
    · rcases w with ⟨a,b,c⟩
      have hb : a^2+b^2+16*c^2 ≤ 52 := by
        have hh := (low (a,b,c)).trans small
        dsimp only at hh
        exact_mod_cast (show (a:ℝ)^2+(b:ℝ)^2+16*(c:ℝ)^2 ≤ 52 by linarith)
      have ha : -7 ≤ a ∧ a ≤ 7 := by constructor <;> nlinarith [sq_nonneg b, sq_nonneg c]
      have hb' : -7 ≤ b ∧ b ≤ 7 := by constructor <;> nlinarith [sq_nonneg a, sq_nonneg c]
      have hc : -1 ≤ c ∧ c ≤ 1 := by constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]
      have he := test ⟨(a+7).toNat,by omega⟩ ⟨(b+7).toNat,by omega⟩
        ⟨(c+1).toNat,by omega⟩
      dsimp only at he
      rw [show ((a+7).toNat:ℤ)-7 = a by omega,show ((b+7).toNat:ℤ)-7 = b by omega,
        show ((c+1).toNat:ℤ)-1 = c by omega] at he
      specialize he hn
      simp only [cShort,Prod.mk.injEq] at he
      rcases he with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
      · exact ⟨0,0,rfl⟩
      · exact ⟨0,1,by simp [cStep]⟩
      · exact ⟨0,2,by simp [Function.iterate_succ_apply,cStep]⟩
    have step (v : Trio) (hv : cHeight T S x v + 1 < cHeight T S x w) (hc : cNorm T S v = 1) :
        cOrbit T S v := by
      apply ih v _ hc
      change ⌊cHeight T S x v⌋₊ < ⌊cHeight T S x w⌋₊
      exact_mod_cast (show (⌊cHeight T S x v⌋₊:ℝ) < ⌊cHeight T S x w⌋₊ by
        linarith [Nat.floor_le (hp v),Nat.lt_floor_add_one (cHeight T S x w)])
    rcases cDecrease h hl hu w hn (lt_of_not_ge small) with h'|h'
    · obtain ⟨i,j,he⟩ := step _ h' ((cNormStep T S w).trans hn)
      exact ⟨i+1,j,he⟩
    · have hn' : cNorm T S (cInv T S w) = 1 := by
        rw [← cNormStep T S (cInv T S w),cRight T S w,hn]
      obtain ⟨i,j,he⟩ := step _ h' hn'
      refine ⟨i,j+1,?_⟩
      rw [Function.iterate_succ_apply', ← he, ← Function.iterate_succ_apply'
        (cStep T S) i (cInv T S w), Function.iterate_succ_apply, cRight T S w]

lemma cPositive {A B C D E F : ℝ} (ha : 0 < A) (hb : 0 < A*B-D^2)
    (hc : 0 ≤ A*B*C + 2*D*E*F - A*F^2 - B*E^2 - C*D^2) (a b c : ℝ) :
    0 ≤ A*a^2 + B*b^2 + C*c^2 + 2*D*a*b + 2*E*a*c + 2*F*b*c := by
  apply nonneg_of_mul_nonneg_right _ (mul_pos ha hb)
  linarith only [mul_nonneg hb.le (sq_nonneg (A*a+D*b+E*c)),
    sq_nonneg ((A*B-D^2)*b+(A*F-D*E)*c),mul_nonneg (mul_nonneg ha.le hc) (sq_nonneg c)]

lemma cHeightAux {B C l u T S x : ℝ}
    (hb : B ≤ 2*S-2*T*x+3*x^2-1/2)
    (hc : C ≤ 2*S^2-T+(3-3*S*T)*x+(S+T^2)*x^2-8)
    (hl : l ≤ S*T-(S+T^2)*x+2*T*x^2)
    (hu : S*T-(S+T^2)*x+2*T*x^2 ≤ u)
    (h₁ : 0 < 5/2*B-T^2)
    (h₂ : ∀ d ∈ [l,u], 0 ≤ 5/2*B*C+2*T*(T^2-2*S)*d-5/2*d^2-B*(T^2-2*S)^2-C*T^2)
    (a b c : ℝ) :
    a^2/2 + b^2/2 + 8*c^2 ≤ 3*a^2+2*T*a*b+2*(T^2-2*S)*a*c+
      (2*S-2*T*x+3*x^2)*b^2+2*(S*T-(S+T^2)*x+2*T*x^2)*b*c+
      (2*S^2-T+(3-3*S*T)*x+(S+T^2)*x^2)*c^2 := by
  have h (d : ℝ) (hd : d ∈ [l,u])
      (he : d*(b*c) ≤ (S*T-(S+T^2)*x+2*T*x^2)*(b*c)) :
      a^2/2 + b^2/2 + 8*c^2 ≤ 3*a^2+2*T*a*b+2*(T^2-2*S)*a*c+
      (2*S-2*T*x+3*x^2)*b^2+2*(S*T-(S+T^2)*x+2*T*x^2)*b*c+
      (2*S^2-T+(3-3*S*T)*x+(S+T^2)*x^2)*c^2 := by
    linarith only [he, cPositive (by norm_num : (0:ℝ)<5/2) h₁ (h₂ d hd) a b c,
      mul_le_mul_of_nonneg_right hb (sq_nonneg b),mul_le_mul_of_nonneg_right hc (sq_nonneg c)]
  rcases le_total 0 (b*c) with h'|h'
  · exact h l (by simp) (mul_le_mul_of_nonneg_right hl h')
  · exact h u (by simp) (mul_le_mul_of_nonpos_right hu h')

end QuarticAndSexticTwistsMordell

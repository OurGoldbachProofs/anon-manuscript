module
public import QuarticAndSexticTwistsMordell.QstUnitSeventeen
public import QuarticAndSexticTwistsMordell.QstThueSeventeen
public import QuarticAndSexticTwistsMordell.QstIntegral

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

lemma n17parity {x y : ℤ} (h : y^2 = x^3 + 17) :
    (x%2=1 ∧ y%2=0) ∨ (x%2=0 ∧ y%2=1) := by
  have he : y^2 % 2 = (x^3+17)%2 := by rw [h]
  have powem (z : ℤ) (i : ℕ) : z^i % 2 = (z%2)^i % 2 :=
    (show z ≡ z%2 [ZMOD 2] from (Int.emod_emod z 2).symm).pow i
  rw [powem,Int.add_emod,powem x] at he
  rcases Int.emod_two_eq_zero_or_one x with hx|hx <;>
    rcases Int.emod_two_eq_zero_or_one y with hy|hy <;>
    rw [hx,hy] at he <;> first | contradiction | omega

theorem norm17_complete : NormDescent17 := by
  intro x y h
  have hx : x ≠ 0 := by
    rintro rfl
    rcases le_or_gt y 0 with hy|hy
    · rcases le_or_gt y (-5) with ha|ha <;> nlinarith
    · rcases le_or_gt y 4 with ha|ha <;> nlinarith
  rcases n17parity h with ⟨h₁,_⟩ | ⟨h₁,h₂⟩
  · have he : n17 (y-1) 2 = x^3 := by unfold n17;linear_combination h
    obtain ⟨q,t,a,b,hu,_,hi,hn⟩ := unit17 hx he ⟨1,-(x/2),by omega⟩
    rcases hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · refine ⟨(1,0,3,3,5),by decide,a,b,?_,?_⟩
      · simp only [evalBinary]; unfold im17 u17 v17 at hi; linear_combination -hi
      · simp only [n17] at hn; linear_combination hn
    · refine ⟨(-1,2,15,39,33),by decide,a,b,?_,?_⟩
      · simp only [evalBinary]; unfold im17 u17 v17 at hi; linear_combination -hi
      · simp only [n17] at hn; linear_combination hn
    · refine ⟨(-1,2,-9,15,-7),by decide,a,b,?_,?_⟩
      · simp only [evalBinary]; unfold im17 u17 v17 at hi; linear_combination -hi
      · simp only [n17] at hn; linear_combination hn
  · obtain ⟨z,hz⟩ : 2 ∣ x := by omega
    have hz' : z ≠ 0 := by omega
    obtain ⟨v,hv⟩ : ∃ v : ℤ, y = 5-4*v ∨ y = 4*v-5 := by
      rcases (show 4 ∣ 5-y ∨ 4 ∣ 5+y by omega) with ⟨v,hv⟩|⟨v,hv⟩ <;> exact ⟨v,by omega⟩
    have he : n17 (1-3*v) v = z^3 := by
      unfold n17
      apply mul_left_cancel₀ (by decide : (8:ℤ) ≠ 0)
      rw [hz] at h
      rcases hv with hv|hv <;> rw [hv] at h <;> linear_combination h
    have ho : IsCoprime z v := by
      refine ⟨z^2,5-2*v,?_⟩
      unfold n17 at he
      linear_combination -he
    obtain ⟨q,t,a,b,hu,hr,hi,hn⟩ := unit17 hz' he ho
    have hf : 2*re17 q t a b+6*im17 q t a b = 2 := by rw [← hr,← hi];ring
    rcases hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · refine ⟨(2,2,18,42,38),by decide,a,b,?_,?_⟩
      · simp only [evalBinary]; unfold re17 im17 u17 v17 at hf;linear_combination hf
      · simp only [n17] at hn;linear_combination hz+2*hn
    · refine ⟨(-2,18,138,354,302),by decide,a,b,?_,?_⟩
      · simp only [evalBinary]; unfold re17 im17 u17 v17 at hf;linear_combination hf
      · simp only [n17] at hn;linear_combination hz+2*hn
    · refine ⟨(-2,2,-6,18,-2),by decide,a,b,?_,?_⟩
      · simp only [evalBinary]; unfold re17 im17 u17 v17 at hf;linear_combination hf
      · simp only [n17] at hn;linear_combination hz+2*hn

theorem hallSeventeen (x y : ℤ) : y^2 = x^3 + 17 ↔ (x,y) ∈ censusSeventeen :=
  all17 norm17_complete thue17_complete x y

end QuarticAndSexticTwistsMordell

import TwistCompatibility.Genus2.Family.PadicPoints

noncomputable section
namespace TwistCompatibility.Genus2.Family.PadicH
open Elliptic.Odd
open Elliptic.Mixed.Isogeny
open scoped Classical

local notation "𝔽" => ZMod 2
local notation "SC" => Elliptic.Odd.Class
variable {p : ℕ} [Fact p.Prime] {h l x : ℚ_[p]} {A D : Bool → SC}

def t (l : ℚ_[p]) (i : Bool) : 𝔽 := (cl l + cl (s p i)).2
def depth (h : ℚ_[p]) : 𝔽 := (cl (h-1)).1

theorem center (B : Collision h l) (i : Bool) : cl l + cl (s p i) = (0,t l i) := by
  apply Prod.ext
  · rw [Prod.fst_add,parity_zero B.unit,parity_zero (s_norm p i),zero_add]
  rfl

theorem opposite (B : Collision h l) (i : Bool) : t l (!i) = 1 + t l i := by
  rw [t,t,s_neg,cl_neg (nonzero_norm (s_norm p i)),B.minus]
  simp only [Prod.snd_add]
  abel

theorem translate (i : Bool) : x-s p i*h = x-s p i-w h i := by unfold w; ring

theorem distant (B : Collision h l) (m : Factors h l x A D) (i : Bool)
    (hx : 1 ≤ ‖x-s p i‖) : A i = D i ∧ A i = cl l + cl (x-s p i) := by
  have hu := (gap_norm h i).trans_lt (B.close.trans_le hx)
  have hz : x ≠ s p i*h := by
    rw [← sub_ne_zero,translate]
    exact sub_ne_zero.mpr (ne_norm hu).symm
  have he := m.2.1 i (sub_ne_zero.mp (norm_pos_iff.mp (zero_lt_one.trans_le hx)))
  rw [m.2.2 i hz,translate,dominates B.odd hu,he]
  exact ⟨rfl,rfl⟩

theorem near_sum (B : Collision h l) (m : Factors h l x A D) (i : Bool)
    (hx : ‖x-s p i‖ < 1) : A i + D i = (0,t l i) := by
  have ht := m.1 (nonzero_norm (near_norm (s_norm p i) hx))
  rw [near_class B.odd (s_norm p i) hx,center B] at ht
  have hd := (distant B m (!i) (away B i hx).1.ge).1
  cases i <;> simp only [Bool.not_true,Bool.not_false] at hd ⊢ <;>
    simp only [total,hd,twice,add_zero,zero_add] at ht <;> exact ht

theorem near_depth (B : Collision h l) (m : Factors h l x A D) (i : Bool)
    (hx : ‖x-s p i‖ < 1) (ht : t l i ≠ 0) : (A i).1 = depth h := by
  have hu : x-s p i ≠ 0 → A i + cl l = cl (x-s p i) := by
    intro hn
    rw [m.2.1 i (sub_ne_zero.mp hn),cancel_pair]
  have hv : x-s p i ≠ w h i → D i + cl l = cl (x-s p i-w h i) := by
    intro hn
    rw [m.2.2 i (sub_ne_zero.mp (by rw [translate]; exact sub_ne_zero.mpr hn)),
      cancel_pair,translate]
  have hs := near_sum B m i hx
  have hn : A i + cl l ≠ D i + cl l := by
    intro e
    rw [add_right_cancel e,twice] at hs
    exact ht (congrArg Prod.snd hs.symm)
  have he : (D i).1 = (A i).1 := by
    have hq := congrArg Prod.fst hs
    rw [Prod.fst_add] at hq
    exact (CharTwo.add_eq_zero.mp hq).symm
  have hp : (A i + cl l).1 = (cl (w h i)).1 ∨ (D i + cl l).1 = (cl (w h i)).1 := by
    rcases pair_depth B.odd (gap_ne B i) hu hv hn with ha|hb|hc
    · exact Or.inl (congrArg Prod.fst ha)
    · exact Or.inr (by rw [hb,parity_same (norm_neg _)])
    exact Or.inl hc.1
  simpa [he,parity_zero B.unit,parity_same (gap_norm h i),depth] using hp

theorem large (B : Collision h l) (m : Factors h l x A D) (hx : 1 < ‖x‖) :
    ∀ i, A i = 0 ∧ D i = 0 := by
  have he (i : Bool) : A i = D i ∧ A i = cl l + cl x := by
    have hh := (s_norm p i).trans_lt hx
    have hv := distant B m i (hx.le.trans (norm_dom hh).ge)
    rwa [dominates B.odd hh] at hv
  have ht := m.1 (norm_pos_iff.mp (zero_lt_one.trans hx))
  rw [total,(he false).1,(he true).1,twice,twice,zero_add] at ht
  intro i
  exact ⟨(he i).2.trans ht.symm,(he i).1.symm.trans ((he i).2.trans ht.symm)⟩

theorem restrictions (B : Collision h l) (m : Factors h l x A D) (i : Bool) :
    (D i).1 = (A i).1 ∧
    (if t l i = 0 then (A i).2 + (D i).2 = 0
      else (A i).1 = depth h * ((A i).2+(D i).2)) := by
  rcases lt_or_ge ‖x-s p i‖ 1 with hx|hx
  · have he := near_sum B m i hx
    have hq := congrArg Prod.fst he
    have hr : (A i).2 + (D i).2 = t l i := congrArg Prod.snd he
    rw [Prod.fst_add] at hq
    refine ⟨(CharTwo.add_eq_zero.mp hq).symm,?_⟩
    rw [hr]
    split
    · assumption
    · rename_i hn
      rw [near_depth B m i hx hn,odd_bit hn,mul_one]
  obtain ⟨hu,hv⟩ := distant B m i hx
  have ha : (A i).1 = 0 := by
    rcases le_or_gt ‖x‖ 1 with ht|ht
    · have he := le_antisymm ((Elliptic.Odd.norm_sub_le x (s p i)).trans (max_le ht (s_norm p i).le)) hx
      rw [hv,Prod.fst_add,parity_zero B.unit,parity_zero he,zero_add]
    rw [(large B m ht i).1]
    rfl
  simp [← hu,ha,CharTwo.add_self_eq_zero]

theorem read (i : Bool) :
    unitSum i (row A D 1) = (A i).2 + (D i).2 := by
  cases i <;> simp [unitSum,row,total] <;> grind

theorem bound (B : Collision h l) (m : Factors h l x A D) (i : Bool) (hi : t l i = 0) :
    row A D ∈ doublePair i (depth h) := by
  have h₀ := (restrictions B m false).1
  have h₁ := (restrictions B m true).1
  have hc (j : Bool) : coordinate j (row A D 0) = (A j).1 := by
    cases j <;> simp [coordinate,row,h₀]
  rw [pair_rule,doubleRule,plane_coordinates,hc,read,read]
  have hu := (restrictions B m i).2
  have hv := (restrictions B m (!i)).2
  rw [ite_eq_left hi] at hu
  rw [opposite B i,hi,add_zero,ite_eq_right one_ne_zero] at hv
  exact ⟨by simp [row,total,h₀,h₁,CharTwo.add_self_eq_zero],hu,hv⟩

theorem upper (B : Collision h l) (i : Bool) (hi : t l i = 0) : image h l ≤ doublePair i (depth h) := by
  rw [image,Submodule.span_le]
  rintro _ ⟨x,y,A,D,_,m,rfl⟩
  exact bound B m i hi

end TwistCompatibility.Genus2.Family.PadicH

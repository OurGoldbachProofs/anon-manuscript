import TwistCompatibility.Elliptic.GlobalPlaces.Finite

noncomputable section
namespace TwistCompatibility.Elliptic.GlobalPlaces
open Descent

def negative (x : ℝ) : F := if x < 0 then 1 else 0

def coordinates (h k x : ℝ) : F × F :=
  (if x = 0 then negative (x-h) + negative (x-k) else negative x,
    if x = h then negative x + negative (x-k) else negative (x-h))

abbrev RealPoint (h k : ℤ) := Option {P : ℝ × ℝ // P.2^2 = P.1*(P.1-h)*(P.1-k)}

def realMap (h k : ℤ) : RealPoint h k → F × F
  | none => 0
  | some p => coordinates h k p.val.1

def realTest (r : ℕ) (a b : F) : F := if r = 1 then a else if r = 2 then b else a+b

theorem negative_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    negative (x*y) = negative x + negative y := by
  simp only [negative,mul_neg_iff]
  rcases lt_or_gt_of_ne hx with u|u <;> rcases lt_or_gt_of_ne hy with v|v <;>
    simp [u,v,u.not_gt,v.not_gt,CharTwo.add_self_eq_zero]

theorem missing_factor {x y h k : ℝ} (hp : y^2 = x*(x-h)*(x-k)) (hh : h ≠ 0) (hx : x ≠ k) :
    (coordinates h k x).1 + (coordinates h k x).2 = negative (x-k) := by
  by_cases hz : x = 0
  · subst x
    simp only [coordinates,↓reduceIte,Ne.symm hh]
    exact (by decide : ∀ a b : F, a+b+a = b) _ _
  by_cases he : x = h
  · simp [coordinates,he,hh,← add_assoc,CharTwo.add_self_eq_zero]
  have ht := negative_mul (mul_ne_zero hz (sub_ne_zero.mpr he)) (sub_ne_zero.mpr hx)
  rw [← hp,negative_mul hz (sub_ne_zero.mpr he),
    show negative (y^2) = 0 by simp [negative,not_lt_of_ge (sq_nonneg y)]] at ht
  simp only [coordinates,↓reduceIte,hz,he]
  exact add_right_cancel (ht.symm.trans (CharTwo.add_self_eq_zero _).symm)

variable {h k : ℤ}

theorem real_upper (s : Distinct h k) (P : RealPoint h k) :
    realTest (realRow h k) (realMap h k P).1 (realMap h k P).2 = 0 := by
  rcases P with _|⟨⟨x,y⟩,he⟩
  · simp [realMap,realTest]
  change y^2 = x*(x-h)*(x-k) at he
  have hh : (h : ℝ) ≠ 0 := Int.cast_ne_zero.mpr s.left
  have hk : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr s.right
  have hd : (h : ℝ) ≠ k := fun e => s.apart (Int.cast_injective e)
  have hx : ¬(x < 0 ∧ x < h ∧ x < k) := by
    rintro ⟨u,v,w⟩
    exact (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg u (sub_neg.mpr v))
      (sub_neg.mpr w)).not_ge (he ▸ sq_nonneg y)
  simp only [realMap,realRow,decide_eq_true_eq,Bool.and_eq_true]
  split
  · rename_i t
    have h0 : (0:ℝ) < h := by exact_mod_cast t.1
    have k0 : (0:ℝ) < k := by exact_mod_cast t.2
    change (coordinates h k x).1 = 0
    by_cases e : x = 0
    · simp [coordinates,e,negative,h0,k0,CharTwo.add_self_eq_zero]
    simp [coordinates,e,negative,show ¬x < 0 from fun u => hx ⟨u,u.trans h0,u.trans k0⟩]
  rename_i ht
  split
  · rename_i hd'
    have hd'' : (h : ℝ) < k := by exact_mod_cast hd'
    have h0 : (h : ℝ) < 0 := by
      exact_mod_cast (show h < 0 by have := s.left; omega)
    change (coordinates h k x).2 = 0
    by_cases e : x = h
    · simp [coordinates,e,negative,h0,sub_neg.mpr hd'',CharTwo.add_self_eq_zero]
    have hn : ¬x < h := fun u => hx ⟨u.trans h0,u,u.trans hd''⟩
    simp [coordinates,e,negative,sub_neg,hn]
  rename_i hd'
  have hd'' : (k : ℝ) < h := by
    exact_mod_cast (show k < h by have := s.apart; omega)
  have k0 : (k : ℝ) < 0 := by
    exact_mod_cast (show k < 0 by have := s.right; omega)
  change (coordinates h k x).1 + (coordinates h k x).2 = 0
  by_cases e : x = k
  · simp [coordinates,e,hd.symm,hk,negative,k0,sub_neg.mpr hd'',CharTwo.add_self_eq_zero]
  have hn : ¬x < k := fun u => hx ⟨u.trans k0,u.trans hd'',u⟩
  rw [missing_factor he hh e]
  simp [negative,sub_neg,hn]

theorem real_iff (s : Distinct h k) (a b : F) :
    (a,b) ∈ Set.range (realMap h k) ↔ realTest (realRow h k) a b = 0 := by
  constructor
  · rintro ⟨P,hP⟩
    have ht := real_upper s P
    rwa [hP] at ht
  intro ht
  have z : ((0:F),0) ∈ Set.range (realMap h k) := ⟨none,rfl⟩
  have hh : (h : ℝ) ≠ 0 := Int.cast_ne_zero.mpr s.left
  have hk : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr s.right
  have hd : (h : ℝ) ≠ k := fun e => s.apart (Int.cast_injective e)
  have f : ∀ u : F, u = 0 ∨ u = 1 := by decide
  simp only [realRow,decide_eq_true_eq,Bool.and_eq_true] at ht
  split at ht
  · rename_i t
    have h0 : (0:ℝ) < h := by exact_mod_cast t.1
    have k0 : (0:ℝ) < k := by exact_mod_cast t.2
    change a = 0 at ht
    subst a
    rcases f b with rfl|rfl
    · exact z
    exact ⟨some ⟨(0,0),by simp⟩,by
      simp [realMap,coordinates,negative,h0,k0,hh.symm,CharTwo.add_self_eq_zero]⟩
  rename_i t
  split at ht
  · rename_i u
    have hk' : (h : ℝ) < k := by exact_mod_cast u
    have h0 : (h : ℝ) < 0 := by
      exact_mod_cast (show h < 0 by have := s.left; omega)
    change b = 0 at ht
    subst b
    rcases f a with rfl|rfl
    · exact z
    exact ⟨some ⟨(h,0),by simp⟩,by
      simp [realMap,coordinates,negative,h0,hh,sub_neg.mpr hk',CharTwo.add_self_eq_zero]⟩
  have kh : (k : ℝ) < h := by
    exact_mod_cast (show k < h by have := s.apart; omega)
  have k0 : (k : ℝ) < 0 := by
    exact_mod_cast (show k < 0 by have := s.right; omega)
  change a+b = 0 at ht
  have e : b = a := add_left_cancel (ht.trans (CharTwo.add_self_eq_zero _).symm)
  subst b
  rcases f a with rfl|rfl
  · exact z
  exact ⟨some ⟨(k,0),by simp⟩,by simp [realMap,coordinates,negative,k0,hk,hd.symm,sub_neg.mpr kh]⟩

end TwistCompatibility.Elliptic.GlobalPlaces

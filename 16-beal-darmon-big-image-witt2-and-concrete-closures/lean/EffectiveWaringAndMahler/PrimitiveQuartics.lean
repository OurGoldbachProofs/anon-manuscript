import Mathlib
import EffectiveWaringAndMahler.PencilToPowers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveWaringAndMahler.PrimitiveQuartics

def clearedRatios (r s t : ℚ) (d : ℕ) := 0 < d ∧
  ∃ a b c : ℕ, (a:ℚ) = |r| * d ∧ (b:ℚ) = |s| * d ∧ (c:ℚ) = |t| * d

theorem clearOne (x : ℚ) (d : ℕ) (h : x.den ∣ d) :
    ∃ a : ℕ, (a:ℚ) = |x| * d := by
  obtain ⟨u,rfl⟩ := h
  refine ⟨x.num.natAbs*u,?_⟩
  have he := (div_eq_iff (by exact_mod_cast x.den_nz : (x.den:ℚ) ≠ 0)).mp (Rat.num_div_den x)
  have ha := congrArg abs he
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℚ) ≤ x.den)] at ha
  rw [Nat.cast_mul,Nat.cast_mul,← mul_assoc,← ha]
  simp

theorem clearThree (r s t : ℚ) : ∃ d, clearedRatios r s t d := by
  let d := r.den*s.den*t.den
  have hd : 0 < d := Nat.mul_pos (Nat.mul_pos r.den_pos s.den_pos) t.den_pos
  obtain ⟨a,ha⟩ := clearOne r d (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  obtain ⟨b,hb⟩ := clearOne s d (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  obtain ⟨c,hc⟩ := clearOne t d (dvd_mul_left _ _)
  exact ⟨d,hd,a,b,c,ha,hb,hc⟩

def primitiveFour (a b c d : ℕ) :=
  ∀ g : ℕ, g ∣ a → g ∣ b → g ∣ c → g ∣ d → g = 1

theorem minimalCoordinates (r s t : ℚ) :
    ∃ a b c d : ℕ, 0 < d ∧ (a:ℚ) = |r| * d ∧ (b:ℚ) = |s| * d ∧ (c:ℚ) = |t| * d ∧
      primitiveFour a b c d := by
  classical
  have hex := clearThree r s t
  let d := Nat.find hex
  obtain ⟨hd,a,b,c,ha,hb,hc⟩ : clearedRatios r s t d := Nat.find_spec hex
  refine ⟨a,b,c,d,hd,ha,hb,hc,?_⟩
  intro g hga hgb hgc hgd
  have hg : 0 < g := Nat.pos_of_dvd_of_pos hgd hd
  have pg : (g:ℚ) ≠ 0 := by positivity
  have aux (x : ℚ) (u : ℕ) (h : g ∣ u) (he : (u:ℚ) = |x| * d) :
      ((u/g:ℕ):ℚ) = |x| * ((d/g:ℕ):ℚ) := by
    apply mul_right_cancel₀ pg
    rw [mul_assoc,← Nat.cast_mul,← Nat.cast_mul,Nat.div_mul_cancel h,Nat.div_mul_cancel hgd,he]
  have hh : clearedRatios r s t (d/g) :=
    ⟨Nat.div_pos (Nat.le_of_dvd hd hgd) hg,a/g,b/g,c/g,
      aux _ _ hga ha,aux _ _ hgb hb,aux _ _ hgc hc⟩
  have hn : d ≤ d/g := Nat.find_min' hex hh
  by_contra hne
  exact (Nat.div_lt_self hd (show 1 < g by omega)).not_ge hn

def solutions : Set (ℕ × ℕ × ℕ × ℕ) :=
  {u | 0 < u.1 ∧ 0 < u.2.1 ∧ 0 < u.2.2.1 ∧ 0 < u.2.2.2 ∧
    u.1^4+u.2.1^4+u.2.2.1^4 = u.2.2.2^4 ∧ primitiveFour u.1 u.2.1 u.2.2.1 u.2.2.2}

def choicesFor (u : ℕ × ℕ × ℕ × ℕ) : Set ℚ :=
  let a := (u.1:ℚ)
  let b := (u.2.1:ℚ)
  let d := (u.2.2.2:ℚ)
  {(a+b)/(2*d),(a-b)/(2*d),(-a+b)/(2*d),(-a-b)/(2*d)}

theorem recoverSigns {r s p : ℚ} {a b d : ℕ} (hd : 0 < d)
    (ha : (a:ℚ) = |r| * d) (hb : (b:ℚ) = |s| * d) (hp : r+s = 2*p) (c : ℕ) :
    p ∈ choicesFor (a,b,c,d) := by
  simp only [choicesFor,Set.mem_insert_iff,Set.mem_singleton_iff,ha,hb]
  rw [show p = (r+s)/2 by linarith]
  rcases le_total 0 r with hr | hr <;> rcases le_total 0 s with hs | hs
  · left;rw [abs_of_nonneg hr,abs_of_nonneg hs];field_simp
  · right;left;rw [abs_of_nonneg hr,abs_of_nonpos hs];field_simp;ring
  · right;right;left;rw [abs_of_nonpos hr,abs_of_nonneg hs];field_simp
  · right;right;right;rw [abs_of_nonpos hr,abs_of_nonpos hs];field_simp;ring

theorem clearImage (p : ℚ) (hp : PencilToPowers.projected p) :
    ∃ u ∈ solutions, p ∈ choicesFor u := by
  obtain ⟨r,s,t,hr,hs,ht,he,hu⟩ := hp
  obtain ⟨a,b,c,d,hd,ha,hb,hc,hg⟩ := minimalCoordinates r s t
  have pos (z : ℚ) (w : ℕ) (hz : z ≠ 0) (hw : (w:ℚ) = |z| * d) : 0 < w := by
    apply (Nat.cast_pos (α := ℚ)).mp
    rw [hw];positivity
  refine ⟨(a,b,c,d),⟨pos r a hr ha,pos s b hs hb,pos t c ht hc,hd,?_,hg⟩,
    recoverSigns hd ha hb hu c⟩
  have eq : (a:ℚ)^4+(b:ℚ)^4+(c:ℚ)^4 = (d:ℚ)^4 := by
    rw [ha,hb,hc,mul_pow,mul_pow,mul_pow,Even.pow_abs (by decide : Even 4),
      Even.pow_abs (by decide : Even 4),Even.pow_abs (by decide : Even 4)]
    linear_combination (d:ℚ)^4*he
  exact_mod_cast eq

theorem infinitelyManyPrimitive : solutions.Infinite := by
  intro hf
  have hb := hf.biUnion (t := choicesFor) (by intro u _; unfold choicesFor; simp)
  apply PencilToPowers.manyNonzero
  apply hb.subset
  intro p hp
  obtain ⟨u,hu,hp'⟩ := clearImage p hp
  exact Set.mem_iUnion₂.mpr ⟨u,hu,hp'⟩

end EffectiveWaringAndMahler.PrimitiveQuartics

#print axioms EffectiveWaringAndMahler.PrimitiveQuartics.clearOne
#print axioms EffectiveWaringAndMahler.PrimitiveQuartics.clearThree
#print axioms EffectiveWaringAndMahler.PrimitiveQuartics.minimalCoordinates
#print axioms EffectiveWaringAndMahler.PrimitiveQuartics.recoverSigns
#print axioms EffectiveWaringAndMahler.PrimitiveQuartics.clearImage
#print axioms EffectiveWaringAndMahler.PrimitiveQuartics.infinitelyManyPrimitive

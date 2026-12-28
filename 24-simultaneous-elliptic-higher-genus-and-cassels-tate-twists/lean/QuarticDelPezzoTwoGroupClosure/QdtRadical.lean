module
public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdt

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  (B : LinearMap.BilinForm K V) (l : V →ₗ[K] K)

/-- The bordered alternating form on V plus one new vector. -/
def bordered (x y : V × K) : K :=
  B x.1 y.1 + x.2 * l y.1 - y.2 * l x.1

theorem bordered_alt (h : B.IsAlt) (x : V × K) : bordered B l x x = 0 := by
  rw [bordered, h x.1, zero_add, sub_self]

theorem radical_border {b : V} (hb : b ∈ B.ker) (hne : l b ≠ 0)
    (hs : ∀ x y, B x y = - B y x) (x : V × K) :
    (∀ y, bordered B l x y = 0) ↔ x.2 = 0 ∧ x.1 ∈ B.ker ⊓ l.ker := by
  have bb : B b = 0 := hb
  constructor
  · intro h
    have p := h (b,0)
    simp only [bordered, hs x.1 b, bb, LinearMap.zero_apply, neg_zero, zero_add,
      zero_mul, sub_zero] at p
    have e := (mul_eq_zero.mp p).resolve_right hne
    refine ⟨e, ?_, ?_⟩
    · apply LinearMap.mem_ker.mpr
      ext v
      simpa [bordered,e] using h (v,0)
    · simpa [bordered,e,LinearMap.mem_ker] using h (0,1)
  · rintro ⟨e,hb',hl⟩ y
    rw [bordered,e, LinearMap.mem_ker.mp hb', LinearMap.mem_ker.mp hl]
    simp

theorem strict_cut [FiniteDimensional K V] {b : V} (hb : b ∈ B.ker) (hne : l b ≠ 0) :
    Module.finrank K ↥(B.ker ⊓ l.ker) < Module.finrank K B.ker := by
  apply Submodule.finrank_lt_finrank_of_lt
  exact ⟨inf_le_left,fun h => hne (LinearMap.mem_ker.mp (h hb).2)⟩

theorem trim_preserving [FiniteDimensional K V] {a b : V}
    (ha : a ∈ B.ker) (hb : b ∈ B.ker) (hz : l a = 0) (hne : l b ≠ 0)
    (hs : ∀ x y, B x y = - B y x) :
    (∀ y, bordered B l (a,0) y = 0) ∧
    (¬ ∀ y, bordered B l (b,0) y = 0) ∧
    Module.finrank K ↥(B.ker ⊓ l.ker) < Module.finrank K B.ker := by
  rw [radical_border B l hb hne hs, radical_border B l hb hne hs]
  exact ⟨⟨rfl,ha,LinearMap.mem_ker.mpr hz⟩,
    fun h => hne (LinearMap.mem_ker.mp h.2.2), strict_cut B l hb hne⟩

theorem switch_width {old now width before after : ℕ}
    (same : old + after = now + before) (bound : before + after ≤ width)
    (par : Even (width - (before + after))) :
    (width < before + before → now < old) ∧
    (width = 9 → before = 4 → 4 ≤ after → now = old+1) ∧
    (width = 8 → 4 ≤ before → 4 ≤ after → now = old) := by
  rw [Nat.even_iff] at par
  omega

theorem prescribed_bit {H : Type} [AddCommGroup H] (x y : H →+ ZMod 2)
    (hx : x ≠ 0) (hy : y ≠ 0) (hne : x ≠ y) (u v : ZMod 2) :
    ∃ t, x t = u ∧ y t = v := by
  have dich : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have hit (f : H →+ ZMod 2) (h : f ≠ 0) : ∃ a, f a = 1 := by
    by_contra no
    exact h (AddMonoidHom.ext fun a => (dich (f a)).resolve_right (fun e => no ⟨a,e⟩))
  obtain ⟨a,ha⟩ := hit x hx
  obtain ⟨b,hb⟩ := hit y hy
  have exists10 : ∃ c, x c = 1 ∧ y c = 0 := by
    rcases dich (y a) with h | h
    · exact ⟨a,ha,h⟩
    obtain ⟨z,hz⟩ := hit (x-y) (sub_ne_zero.mpr hne)
    rw [AddMonoidHom.sub_apply] at hz
    rcases dich (x z) with f|f <;> rcases dich (y z) with g|g
    · simp [f,g] at hz
    · exact ⟨z+a,by simp [f,ha],by rw [map_add,g,h]; decide⟩
    · exact ⟨z,f,g⟩
    · simp [f,g] at hz
  obtain ⟨c,hc,yc⟩ := exists10
  have exists01 : ∃ d, x d = 0 ∧ y d = 1 := by
    rcases dich (x b) with h|h
    · exact ⟨b,h,hb⟩
    · exact ⟨b+c,by rw [map_add,h,hc]; decide,by simp [hb,yc]⟩
  obtain ⟨d,xd,yd⟩ := exists01
  rcases dich u with rfl|rfl <;> rcases dich v with rfl|rfl
  · exact ⟨0,map_zero _,map_zero _⟩
  · exact ⟨d,xd,yd⟩
  · exact ⟨c,hc,yc⟩
  · exact ⟨c+d,by simp [hc,xd],by simp [yc,yd]⟩

end Qdt

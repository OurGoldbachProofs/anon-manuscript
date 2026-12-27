import TranscendentalK3AndEtaleBrauerObstructions.TkeQuaternionChange

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! A comparison on any overlap of the four quaternion charts,
including affine coordinate rings where the chosen factors are units. -/

namespace TranscendentalK3AndEtaleBrauerObstructions
namespace Surface

variable {R : Type*} [CommRing R] {M u v x y z b c : R}

def Chart (u v b : R) : Prop :=
  ∃ n d : R, (n = u+v ∨ n = u+2*v) ∧ (d = u ∨ d = v) ∧ IsUnit n ∧ IsUnit d ∧ b*d = n

theorem Chart.unit (h : Chart u v b) : IsUnit b := by
  obtain ⟨n,d,_,_,hn,_,hb⟩ := h
  rw [← hb] at hn
  exact (IsUnit.mul_iff.mp hn).1

theorem norm_of_factors {a d : R} (hd : IsUnit d)
    (h : a*d = x^2 - M*y^2) : ∃ s t : R, a = d * (s^2 - M*t^2) := by
  obtain ⟨e,he⟩ := hd.exists_right_inv
  refine ⟨x*e,y*e,?_⟩
  calc
    a = a*(d*e)^2 := by rw [he,one_pow,mul_one]
    _ = _ := by linear_combination d * e^2 * h

theorem norm_of_choice {a d : R} (hd : IsUnit d) (h : u*v = x^2 - M*y^2)
    (ha : a = u ∨ a = v) (he : d = u ∨ d = v) :
    ∃ s t : R, a = d * (s^2 - M*t^2) := by
  by_cases hn : a = d
  · exact ⟨1,0,by simp [hn]⟩
  apply norm_of_factors (x := x) (y := y) hd
  rcases ha with rfl|rfl <;> rcases he with rfl|rfl
  · exact (hn rfl).elim
  · exact h
  · rw [mul_comm]
    exact h
  · exact (hn rfl).elim

theorem chart_norm (h : On M u v x y z) (hb : Chart u v b) (hc : Chart u v c) :
    ∃ s t : R, b = c * (s^2 - M*t^2) := by
  obtain ⟨n,d,hn,hd,_,hud,hb⟩ := hb
  obtain ⟨n',d',hn',hd',hun',_,hc⟩ := hc
  obtain ⟨f,g,h₁⟩ := norm_of_choice hun' h.2 hn hn'
  obtain ⟨r,s,h₂⟩ := norm_of_choice hud h.1 hd' hd
  refine ⟨f*r + M*g*s, f*s + g*r, hud.mul_right_cancel ?_⟩
  rw [hb,h₁,← hc,h₂]
  ring

theorem chart_equiv (h : On M u v x y z) (hb : Chart u v b) (hc : Chart u v c) :
    Nonempty (QuaternionAlgebra R M 0 b ≃ₐ[R] QuaternionAlgebra R M 0 c) := by
  obtain ⟨s,t,he⟩ := chart_norm h hb hc
  have hu := hb.unit
  rw [he] at hu
  obtain ⟨w,hw⟩ := (IsUnit.mul_iff.mp hu).2.exists_right_inv
  exact ⟨normChange s t w he hw⟩

variable {F : Type*} [Field F] {m a d p q r : F}

theorem chart_ratio (hp : p = a+d ∨ p = a+2*d) (hq : q = a ∨ q = d)
    (hn : p ≠ 0) (hd : q ≠ 0) : Chart a d (p/q) :=
  ⟨p,q,hp,hq,isUnit_iff_ne_zero.mpr hn,isUnit_iff_ne_zero.mpr hd,div_mul_cancel₀ p hd⟩

theorem has_chart (ns : ¬ IsSquare m) (h : On m a d p q r) (nz : Nonzero a d p q r) :
    ∃ t : F, Chart a d t := by
  obtain ⟨h₁,h₂⟩ := chart_coverage ns h nz
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
  · exact ⟨_,chart_ratio (.inl rfl) (.inl rfl) h₂ h₁⟩
  · exact ⟨_,chart_ratio (.inr rfl) (.inl rfl) h₂ h₁⟩
  · exact ⟨_,chart_ratio (.inl rfl) (.inr rfl) h₂ h₁⟩
  · exact ⟨_,chart_ratio (.inr rfl) (.inr rfl) h₂ h₁⟩

theorem square_chart_split [NeZero (2 : F)] (hm : m ≠ 0) (hs : IsSquare m)
    {t : F} (ht : Chart a d t) :
    Nonempty (QuaternionAlgebra F m 0 t ≃ₐ[F] Matrix (Fin 2) (Fin 2) F) := by
  obtain ⟨s,he⟩ := hs
  exact ⟨splitQuaternion s hm (by rw [sq, ← he]) ht.unit.ne_zero⟩

end Surface
end TranscendentalK3AndEtaleBrauerObstructions

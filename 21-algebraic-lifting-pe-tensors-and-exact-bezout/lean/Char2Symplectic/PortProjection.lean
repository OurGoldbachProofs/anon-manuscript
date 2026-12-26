import Char2Symplectic.HermExchange

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Hermitian
open scoped symmDiff
variable {ι : Type*} {R : Set ι → Prop}

def connect (p q : ι) (R : Set ι → Prop) (X : Set ι) : Prop :=
  p ∉ X ∧ q ∉ X ∧ (R X ∨ R (X ∪ {p,q}))

theorem onPorts (p q : ι) {X Y : Set ι} (d : p ≠ q)
    (hx : R X) (hy : R Y) (h : ExchangeLaw R)
    (a : p ∈ X ↔ q ∈ X) (b : p ∈ Y ↔ q ∈ Y)
    {i : ι} (hi : i ∈ X ∆ Y) (ip : i ≠ p) (iq : i ≠ q) :
    ∃ j ∈ X ∆ Y, j ≠ p ∧ j ≠ q ∧
      (R (X ∆ {i,j}) ∨ R ((X ∆ {i,j}) ∆ {p,q})) := by
  have move (u v : ι) (uv : u ≠ v) (iu : i ≠ u) (iv : i ≠ v)
      (hu : u ∈ X ∆ Y) (hv : v ∈ X ∆ Y) (hr : R (X ∆ {i,u})) :
      ∃ j ∈ X ∆ Y, j ≠ u ∧ j ≠ v ∧ R ((X ∆ {i,j}) ∆ {u,v}) := by
    have hv' : v ∈ (X ∆ {i,u}) ∆ Y := by
      simp only [Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_singleton_iff] at *
      grind
    obtain ⟨j,hj,hr'⟩ := h hr hy v hv'
    by_cases e : j = v
    · subst j
      refine ⟨i, hi, iu, iv, ?_⟩
      rw [show ((X ∆ {i,i}) ∆ {u,v}) = ((X ∆ {i,u}) ∆ {v,v}) by
        ext z
        simp only [Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        grind]
      exact hr'
    have f : j ≠ u ∧ j ≠ i ∧ j ∈ X ∆ Y := by
      simp only [Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_singleton_iff] at *
      grind
    refine ⟨j,f.2.2,f.1,e,?_⟩
    rw [show ((X ∆ {i,j}) ∆ {u,v}) = ((X ∆ {i,u}) ∆ {v,j}) by
      ext z
      simp only [Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      grind]
    exact hr'
  have both : p ∈ X ∆ Y ↔ q ∈ X ∆ Y := by simp only [Set.mem_symmDiff, a, b]
  obtain ⟨j,hj,hf⟩ := h hx hy i hi
  by_cases jp : j = p
  · subst j
    obtain ⟨z,hz,zp,zq,hr⟩ := move p q d ip iq hj (both.mp hj) hf
    exact ⟨z,hz,zp,zq,.inr hr⟩
  by_cases jq : j = q
  · subst j
    obtain ⟨z,hz,zq,zp,hr⟩ := move q p d.symm iq ip hj (both.mpr hj) hf
    rw [Set.pair_comm q p] at hr
    exact ⟨z,hz,zp,zq,.inr hr⟩
  exact ⟨j,hj,jp,jq,.inl hf⟩

theorem connect_exchange {p q : ι} (hne : p ≠ q) (h : ExchangeLaw R) :
    ExchangeLaw (connect p q R) := by
  have extend (X : Set ι) (hx : connect p q R X) :
      ∃ U, R U ∧ (p ∈ U ↔ q ∈ U) ∧ ∀ z, z ≠ p → z ≠ q → (z ∈ U ↔ z ∈ X) := by
    rcases hx with ⟨hp,hq,hx|hx⟩
    · exact ⟨X,hx,by simp [hp,hq],fun _ _ _ => Iff.rfl⟩
    exact ⟨X ∪ {p,q},hx,by simp,fun z zp zq => by simp [zp,zq]⟩
  intro X Y hx hy i hi
  obtain ⟨U,hu,au,eu⟩ := extend X hx
  obtain ⟨V,hv,av,ev⟩ := extend Y hy
  have ni : i ≠ p ∧ i ≠ q := by
    have := hx.1
    have := hx.2.1
    have := hy.1
    have := hy.2.1
    simp only [Set.mem_symmDiff] at hi
    grind
  have lift (z : ι) (zp : z ≠ p) (zq : z ≠ q) :
      z ∈ U ∆ V ↔ z ∈ X ∆ Y := by
    simp only [Set.mem_symmDiff, eu z zp zq, ev z zp zq]
  obtain ⟨j,hj,jp,jq,hr⟩ := onPorts p q hne hu hv h au av
    ((lift i ni.1 ni.2).mpr hi) ni.1 ni.2
  refine ⟨j,(lift j jp jq).mp hj,?_,?_,?_⟩
  · simp [Set.mem_symmDiff, hx.1, ni.1.symm, jp.symm]
  · simp [Set.mem_symmDiff, hx.2.1, ni.2.symm, jq.symm]
  have hp := hx.1
  have hq := hx.2.1
  have eq (Z : Set ι) (hz : p ∈ Z ↔ q ∈ Z)
      (hZ : ∀ z, z ≠ p → z ≠ q → (z ∈ Z ↔ z ∈ X ∆ {i,j})) (hf : R Z) :
      R (X ∆ {i,j}) ∨ R ((X ∆ {i,j}) ∪ {p,q}) := by
    by_cases e : p ∈ Z
    · right
      convert hf using 1
      ext z
      by_cases zp : z = p
      · subst z
        simp [e]
      by_cases zq : z = q
      · subst z
        simp [hz.mp e]
      simp [zp,zq,hZ z zp zq]
    left
    convert hf using 1
    ext z
    by_cases zp : z = p
    · subst z
      simp [Set.mem_symmDiff, hp, ni.1.symm, jp.symm, e]
    by_cases zq : z = q
    · subst z
      simp [Set.mem_symmDiff, hq, ni.2.symm, jq.symm, ← hz, e]
    exact (hZ z zp zq).symm
  rcases hr with hr|hr
  · refine eq _ ?_ ?_ hr
    · simp [Set.mem_symmDiff, ni.1.symm, ni.2.symm, jp.symm, jq.symm, au]
    intro z zp zq
    simp only [Set.mem_symmDiff, eu z zp zq]
  refine eq _ ?_ ?_ hr
  · simp [Set.mem_symmDiff, ni.1.symm, ni.2.symm, jp.symm, jq.symm, au]
  intro z zp zq
  simp [Set.mem_symmDiff, eu z zp zq, zp, zq]

theorem noThreeCopies (h : ExchangeLaw R) {X Y : Set ι} (hx : R X) (hy : R Y)
    {a b c : ι} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : a ∈ X ∆ Y) (hb : b ∈ X ∆ Y) (hc : c ∈ X ∆ Y) :
    ∃ Z, R Z ∧ a ∈ X ∆ Z ∧ (b ∉ X ∆ Z ∨ c ∉ X ∆ Z) ∧ Z ≠ Y := by
  obtain ⟨j,_,hz⟩ := h hx hy a ha
  refine ⟨X ∆ {a,j},hz,?_,?_,?_⟩
  · simp [symmDiff_symmDiff_cancel_left]
  · simp only [symmDiff_symmDiff_cancel_left, Set.mem_insert_iff, Set.mem_singleton_iff]
    grind
  intro e
  rw [← e, symmDiff_symmDiff_cancel_left] at hb hc
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb hc
  grind

end Char2Symplectic.Hermitian

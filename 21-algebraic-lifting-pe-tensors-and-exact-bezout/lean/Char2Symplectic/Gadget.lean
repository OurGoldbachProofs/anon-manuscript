import Char2Symplectic.SixPorts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Hermitian
open scoped symmDiff
variable {ι : Type*} {R : Set ι → Prop}

theorem onEvenPorts (p q : ι) {X Y : Set ι} (d : p ≠ q)
    (hx : R X) (hy : R Y) (h : EvenMoves R)
    (a : p ∈ X ↔ q ∈ X) (b : p ∈ Y ↔ q ∈ Y)
    {i : ι} (hi : i ∈ X ∆ Y) (ip : i ≠ p) (iq : i ≠ q) :
    ∃ j ∈ X ∆ Y, i ≠ j ∧ j ≠ p ∧ j ≠ q ∧
      (R (X ∆ {i,j}) ∨ R ((X ∆ {i,j}) ∆ {p,q})) := by
  have move (u v : ι) (uv : u ≠ v) (iu : i ≠ u) (iv : i ≠ v)
      (hu : u ∈ X ∆ Y) (hv : v ∈ X ∆ Y) (hr : R (X ∆ {i,u})) :
      ∃ j ∈ X ∆ Y, i ≠ j ∧ j ≠ u ∧ j ≠ v ∧ R ((X ∆ {i,j}) ∆ {u,v}) := by
    have hv' : v ∈ (X ∆ {i,u}) ∆ Y := by
      simp only [Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_singleton_iff] at *
      grind
    obtain ⟨j,hj,dj,hr'⟩ := h hr hy v hv'
    have e := Ne.symm dj
    have f : j ≠ u ∧ j ≠ i ∧ j ∈ X ∆ Y := by
      simp only [Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_singleton_iff] at *
      grind
    refine ⟨j,f.2.2,f.2.1.symm,f.1,e,?_⟩
    rw [show ((X ∆ {i,j}) ∆ {u,v}) = ((X ∆ {i,u}) ∆ {v,j}) by
      ext z
      simp only [Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      grind]
    exact hr'
  have both : p ∈ X ∆ Y ↔ q ∈ X ∆ Y := by simp only [Set.mem_symmDiff, a, b]
  obtain ⟨j,hj,ij,hf⟩ := h hx hy i hi
  by_cases jp : j = p
  · subst j
    obtain ⟨z,hz,iz,zp,zq,hr⟩ := move p q d ip iq hj (both.mp hj) hf
    exact ⟨z,hz,iz,zp,zq,.inr hr⟩
  by_cases jq : j = q
  · subst j
    obtain ⟨z,hz,iz,zq,zp,hr⟩ := move q p d.symm iq ip hj (both.mpr hj) hf
    rw [Set.pair_comm q p] at hr
    exact ⟨z,hz,iz,zp,zq,.inr hr⟩
  exact ⟨j,hj,ij,jp,jq,.inl hf⟩

theorem connect_even {p q : ι} (hne : p ≠ q) (h : EvenMoves R) :
    EvenMoves (connect p q R) := by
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
  obtain ⟨j,hj,ij,jp,jq,hr⟩ := onEvenPorts p q hne hu hv h au av
    ((lift i ni.1 ni.2).mpr hi) ni.1 ni.2
  refine ⟨j,(lift j jp jq).mp hj,ij,?_,?_,?_⟩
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

end Char2Symplectic.Hermitian

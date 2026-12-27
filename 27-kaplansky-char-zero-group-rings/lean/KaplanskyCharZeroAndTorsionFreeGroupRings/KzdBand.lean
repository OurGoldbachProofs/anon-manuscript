import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdAtoms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

noncomputable def band (w : Level) := AddSubgroup.closure
  {x : BinaryRing | ∃ v i, w ≤ level i ∧ x = sh v * atom i}

def initial (w : Level) (x : BinaryRing) :=
  ∃ i, level i = w ∧ x - atom i ∈ band (w+epsP)

def raises (w : Level) (a : BinaryRing) :=
  ∀ ⦃v : Level⦄ ⦃x : BinaryRing⦄, x ∈ band v → a*x ∈ band (w+v)

def actsP (w : Level) (a : BinaryRing) :=
  raises w a ∧ ∀ {v x}, initial v x → initial (w+v) (a*x)

variable {x y a b : BinaryRing} {u v w : Level}

theorem bandMono (h : u ≤ v) (hx : x ∈ band v) : x ∈ band u := by
  exact AddSubgroup.closure_mono (h := {z | ∃ r i, v ≤ level i ∧ z = sh r * atom i})
    (k := {z | ∃ r i, u ≤ level i ∧ z = sh r * atom i})
    (by rintro _ ⟨r,i,h',eq⟩; exact ⟨r,i,h.trans h',eq⟩) hx

theorem bandAtom (i : IndexP) : atom i ∈ band (level i) :=
  AddSubgroup.subset_closure ⟨0,i,le_rfl,by rw [shZero, one_mul]⟩

theorem starts (i : IndexP) : initial (level i) (atom i) :=
  ⟨i,rfl,by rw [sub_self]; exact (band _).zero_mem⟩

theorem approx (hx : initial v x) (h : y-x ∈ band (v+epsP)) : initial v y := by
  obtain ⟨i,hi,he⟩ := hx
  exact ⟨i,hi,by simpa only [sub_add_sub_cancel] using (band _).add_mem h he⟩

theorem initMem (h : initial v x) : x ∈ band v := by
  obtain ⟨i,rfl,hx⟩ := h
  have h' := bandMono (le_add_of_nonneg_right epsPos.le) hx
  simpa only [sub_add_cancel] using (band _).add_mem h' (bandAtom i)

theorem raisesTest (h : ∀ t i, a * (sh t * atom i) ∈ band (w+level i)) :
    raises w a := by
  intro v x hx
  induction hx using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨t,i,hi,rfl⟩ := hz
    exact bandMono (add_le_add_right hi _) (h t i)
  | zero => rw [mul_zero]; exact (band _).zero_mem
  | add f g _ _ ih jh => rw [mul_add]; exact (band _).add_mem ih jh
  | neg f _ ih => rw [mul_neg]; exact (band _).neg_mem ih

theorem actionTest (ha : raises w a) (h : ∀ i, initial (w+level i) (a*atom i)) : actsP w a := by
  refine ⟨ha,?_⟩
  rintro v x ⟨i,rfl,hx⟩
  apply approx (h i)
  rw [← mul_sub, add_assoc]
  exact ha hx

theorem raisesMul (ha : raises u a) (hb : raises v b) : raises (u+v) (a*b) := by
  intro w x hx
  rw [mul_assoc, add_assoc]
  exact ha (hb hx)

theorem actionMul (ha : actsP u a) (hb : actsP v b) : actsP (u+v) (a*b) := by
  refine ⟨raisesMul ha.1 hb.1,?_⟩
  intro w x hx
  rw [add_assoc, mul_assoc]
  exact ha.2 (hb.2 hx)

theorem shStable (t : Lattice) (hx : x ∈ band v) : sh t * x ∈ band v := by
  induction hx using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨s,i,hi,rfl⟩ := hz
    exact AddSubgroup.subset_closure ⟨t+s,i,hi,by rw [shAdd,mul_assoc]⟩
  | zero => rw [mul_zero]; exact (band _).zero_mem
  | add f g _ _ ih jh => rw [mul_add]; exact (band _).add_mem ih jh
  | neg f _ ih => rw [mul_neg]; exact (band _).neg_mem ih

end KaplanskyCharZeroAndTorsionFreeGroupRings

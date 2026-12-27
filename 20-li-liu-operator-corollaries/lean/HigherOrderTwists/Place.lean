import HigherOrderTwists.Descent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherOrderTwists

/-- Strict local comparison and reciprocity for a transverse change. -/
def LocalTate (a b c d i j x y u v : ℕ) : Prop :=
  i ≤ 1 ∧ j ≤ 1 ∧ x ≤ a ∧ y ≤ b ∧ c+x = a+u ∧ d+y = b+v ∧
  u+y ≤ j ∧ v+x ≤ i ∧ u+y+i = v+x+j

def Chart (a b : ℕ) (m : ℕ → ℕ → ℕ × ℕ) : Prop :=
  ∀ i j : ℕ, i ≤ 1 → j ≤ 1 →
  ∃ u v, LocalTate a b (m i j).1 (m i j).2 i j (min a i) (min b j) u v

def TorsionChart (a b : ℕ) (m : ℕ → ℕ × ℕ) : Prop :=
  ∀ j : ℕ, j ≤ 1 →
  ∃ u, LocalTate a b (m j).1 (m j).2 1 j 0 (min b j) u 1

theorem loss_bound {a b c d i j x y u v : ℕ}
    (h : LocalTate a b c d i j x y u v) :
    (a-1)+(b-1) ≤ c+d ∧ (v=1 → 1+a+(b-1) ≤ c+d) := by
  unfold LocalTate at h
  omega

theorem old_iff {a b r : ℕ} {m : ℕ → ℕ → ℕ × ℕ} (H : Chart a b m) (hr : r ≤ 1) :
    (∃ i j, i ≤ 1 ∧ j ≤ 1 ∧ (m i j).1+(m i j).2=r) ↔ a-1+(b-1) ≤ r := by
  constructor
  · rintro ⟨i,j,hi,hj,e⟩
    obtain ⟨_,_,h⟩ := H i j hi hj
    have := (loss_bound h).1
    omega
  intro ha
  by_cases e : a-1+(b-1)=r
  · obtain ⟨u,v,h⟩ := H (min a 1) (min b 1) (by omega) (by omega)
    refine ⟨min a 1,min b 1,by omega,by omega,?_⟩
    unfold LocalTate at h
    omega
  by_cases s : a+b=1
  · obtain ⟨u,v,h⟩ := H 0 0 (by omega) (by omega)
    refine ⟨0,0,by omega,by omega,?_⟩
    unfold LocalTate at h
    omega
  · obtain ⟨u,v,h⟩ := H 1 0 (by omega) (by omega)
    refine ⟨1,0,by omega,by omega,?_⟩
    unfold LocalTate at h
    omega

theorem torsion_iff {a b r : ℕ} {m : ℕ → ℕ × ℕ} (H : TorsionChart a b m) (hr : r ≤ 1) :
    (∃ j, j ≤ 1 ∧ (m j).1+(m j).2=1+r) ↔ a+(b-1) ≤ r := by
  constructor
  · rintro ⟨j,hj,e⟩
    obtain ⟨u,h⟩ := H j hj
    have := (loss_bound h).2 rfl
    omega
  intro ha
  by_cases e : a+(b-1)=r
  · obtain ⟨u,h⟩ := H (min b 1) (by omega)
    refine ⟨min b 1,by omega,?_⟩
    unfold LocalTate at h
    omega
  by_cases hb : b=0
  · obtain ⟨u,h⟩ := H 1 (by omega)
    refine ⟨1,by omega,?_⟩
    unfold LocalTate at h
    omega
  · obtain ⟨u,h⟩ := H 0 (by omega)
    refine ⟨0,by omega,?_⟩
    unfold LocalTate at h
    omega

theorem fixed_equal_characters {a b c d i j x y u v : ℕ}
    (h : LocalTate a b c d i j x y u v) (e : i=j) :
    c+d+2*(x+y) = a+b+2*(u+y) := by
  unfold LocalTate at h
  omega

end HigherOrderTwists

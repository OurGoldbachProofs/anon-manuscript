import BergeFulkersonAndCubicMatchingSystems.BfmMazPetersen
import BergeFulkersonAndCubicMatchingSystems.BfmMazSplice

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Maz

/-! Two binary columns of weight two leave at least two rows unused.
Reserve two such rows for the deleted pair of independent edges.
The two residual corner constraints then have weight two each. -/

def support (x : Fin 6 → ℕ) : Finset (Fin 6) := Finset.univ.filter fun i => x i = 1

theorem support_mass (x : Fin 6 → ℕ) (h : ∀ i, x i ≤ 1) :
    (support x).card = mass x := by
  have he : ∀ i, (if x i = 1 then 1 else 0) = x i := by
    intro i
    have := h i
    split <;> omega
  have hs : mass x = ∑ i, x i := six_as_sum (fun i (_ : Unit) => x i) ()
  have hs' := Finset.sum_boole (R := ℕ) (fun i => x i = 1) Finset.univ
  simp only [he, Nat.cast_id] at hs'
  exact hs'.symm.trans hs.symm

theorem residual (x y : Fin 6 → ℕ) (hx : mass x = 2) (hy : mass y = 2)
    (hle : ∀ i, x i + y i ≤ 1) :
    ∃ z, mass z = 2 ∧ ∀ i, x i + y i + z i = 1 := by
  let z := fun i => 1 - (x i + y i)
  have hz : ∀ i, x i + y i + z i = 1 := fun i => Nat.add_sub_of_le (hle i)
  have h₀ := hz 0
  have h₁ := hz 1
  have h₂ := hz 2
  have h₃ := hz 3
  have h₄ := hz 4
  have h₅ := hz 5
  refine ⟨z,?_,hz⟩
  unfold mass at hx hy ⊢
  omega

theorem two_spare (x y : Fin 6 → ℕ) (hx : mass x = 2) (hy : mass y = 2)
    (ux : ∀ i, x i ≤ 1) (uy : ∀ i, y i ≤ 1) :
    ∃ r, mass r = 2 ∧ (∀ i, x i + r i ≤ 1) ∧ (∀ i, y i + r i ≤ 1) := by
  let s := (support x ∪ support y)ᶜ
  have hc : 1 < s.card := by
    have h := Finset.card_union_le (support x) (support y)
    rw [support_mass x ux, support_mass y uy, hx, hy] at h
    unfold s
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hc
  let r := fun i => if i = a ∨ i = b then 1 else 0
  have hr : support r = {a,b} := by
    ext i
    by_cases hi : i = a <;> simp [support,r,hi]
  have hm : mass r = 2 := by
    rw [← support_mass r (by intro i; unfold r; split <;> decide),hr]
    simp [hab]
  simp only [s,Finset.mem_compl,Finset.mem_union,support,Finset.mem_filter,
    Finset.mem_univ,true_and] at ha hb
  refine ⟨r,hm,?_,?_⟩
  · intro i
    have := ux i
    unfold r
    grind
  · intro i
    have := uy i
    unfold r
    grind

theorem extend_columns (x y : Fin 6 → ℕ) (hx : mass x = 2) (hy : mass y = 2)
    (ux : ∀ i, x i ≤ 1) (uy : ∀ i, y i ≤ 1) :
    ∃ r p q, mass r = 2 ∧ mass p = 2 ∧ mass q = 2 ∧
      (∀ i, x i + r i + p i = 1) ∧ (∀ i, y i + r i + q i = 1) := by
  obtain ⟨r,hr,hrx,hry⟩ := two_spare x y hx hy ux uy
  obtain ⟨p,hp,hxp⟩ := residual x r hx hr hrx
  obtain ⟨q,hq,hyq⟩ := residual y r hy hr hry
  exact ⟨r,p,q,hr,hp,hq,hxp,hyq⟩

end Bfm.Maz

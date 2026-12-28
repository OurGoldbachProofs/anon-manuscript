module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseMordellWall
public import ErdosStrausSierpinskiAndEgyptianSystems.EseSalez
public import ErdosStrausSierpinskiAndEgyptianSystems.EseSize

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese

/-- The polynomial certificate condition permits a finite menu of triples.
One polynomial identity on the entire progression is a singleton menu. -/
def Omega (k m r : ℕ) : Prop :=
  ∃ (L : List (Fin 3 → Polynomial ℚ)) (B : ℕ), ∀ n > B, Nat.ModEq m n r →
    ∃ P ∈ L, Wall.Works k n P

/-- Projection of the certified progressions onto the new coordinate. -/
def modularFilter (k h q r : ℕ) : Prop :=
  ∃ b, b % h = 1 ∧ b % q = r ∧ Omega k (Nat.lcm h q) b

theorem works_sol {k n : ℕ} {P : Fin 3 → Polynomial ℚ} (h : Wall.Works k n P) :
    Sol k n := by
  obtain ⟨f,_,hf,e⟩ := h
  rw [Fin.prod_univ_three,Wall.omitted_three,← mul_assoc,← mul_assoc] at e
  exact ⟨_,_,_,hf 0,hf 1,hf 2,e⟩

theorem omegaSound {k m r : ℕ} (hk : 0 < k) (hm : 0 < m) (z : Omega k m r) :
    Covered k m r := by
  obtain ⟨L,B,h⟩ := z
  obtain ⟨D,C,hD,v⟩ := Wall.finite_descent hk L
  intro b hb he
  let u := B+C+1
  let n := b+u*(m*D)
  have l : u ≤ u*(m*D) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hm hD)
  have e : Nat.ModEq (m*D) n b := Nat.add_mul_modulus_modEq_iff.mpr Nat.ModEq.rfl
  obtain ⟨P,hP,g⟩ := h n (by unfold n; unfold u at *; omega) ((e.of_mul_right D).trans he)
  exact works_sol (v (n:=n) (b:=b) (by unfold n; unfold u at *; omega) hb
    (Nat.le_add_right _ _) (e.of_mul_left m) P hP g)

theorem modularSound {k h q r n : ℕ} (hk : 0 < k) (hh : 0 < h) (hq : 0 < q)
    (hn : 0 < n) (a : n % h = 1) (b : n % q = r) (z : modularFilter k h q r) :
    Sol k n := by
  obtain ⟨s,u,v,f⟩ := z
  exact omegaSound hk (Nat.lcm_pos hh hq) f hn
    (Nat.modEq_and_modEq_iff_modEq_lcm.mp ⟨a.trans u.symm,b.trans v.symm⟩)

theorem salezSound {q n : ℕ} (hq : Nat.Prime q) (hn : 0 < n) (a : n % 24 = 1)
    (z : modularFilter 4 24 q (n % q)) : Sol 4 n :=
  modularSound (by decide) (by decide) hq.pos hn a rfl z

theorem sierpinskiSound {q n : ℕ} (hq : Nat.Prime q) (hn : 0 < n) (a : n % 60 = 1)
    (z : modularFilter 5 60 q (n % q)) : Sol 5 n :=
  modularSound (by decide) (by decide) hq.pos hn a rfl z

theorem oneMissing {k h q : ℕ} (hk : 3 < k) (hh : 1 < h) (hq : 1 < q) :
    ¬ modularFilter k h q 1 := by
  intro t
  have v := modularSound (by omega : 0 < k) (by omega : 0 < h) (by omega : 0 < q)
    (by decide : 0 < 1) (Nat.mod_eq_of_lt hh) (Nat.mod_eq_of_lt hq) t
  have u := v.size
  omega

end Ese

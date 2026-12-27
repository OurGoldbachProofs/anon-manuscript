import Mathlib
import ErdosGyarfasPowerOfTwoCycles.EgpCycles

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ErdosGyarfasPowerOfTwoCycles

variable {V : Type*} {G : SimpleGraph V} {a b c d e x : V}

def Mark (G : SimpleGraph V) (u v : V) : Prop := ∃ w, G.Adj u w ∧ G.Adj v w

theorem pentagonOutside (bad : ¬ HasCycle G 4) (ab : G.Adj a b) (bc : G.Adj b c)
    (cd : G.Adj c d) (de : G.Adj d e) (ea : G.Adj e a)
    (ac : a ≠ c) (bd : b ≠ d) (ce : c ≠ e) (da : d ≠ a) (_eb : e ≠ b)
    (ax : G.Adj a x) (bx : G.Adj b x) :
    a ≠ x ∧ b ≠ x ∧ c ≠ x ∧ d ≠ x ∧ e ≠ x := by
  refine ⟨ax.ne,bx.ne,?_,?_,?_⟩
  · rintro rfl
    exact bad (square ax cd de ea da.symm ce)
  · rintro rfl
    exact bad (square ab bc cd ax.symm ac bd)
  · rintro rfl
    exact bad (square bc cd de bx.symm bd ce)

theorem pentagonDetour (bad : ¬ HasCycle G 4) (ab : G.Adj a b) (bc : G.Adj b c)
    (cd : G.Adj c d) (de : G.Adj d e) (ea : G.Adj e a)
    (ac : a ≠ c) (bd : b ≠ d) (ce : c ≠ e) (da : d ≠ a) (eb : e ≠ b)
    (p : Mark G a b) (q : Mark G b c) (r : Mark G c d) : HasCycle G 8 := by
  obtain ⟨x,ax,bx⟩ := p
  obtain ⟨y,by',cy⟩ := q
  obtain ⟨z,cz,dz⟩ := r
  obtain ⟨ax',bx',cx,dx,ex⟩ := pentagonOutside bad ab bc cd de ea ac bd ce da eb ax bx
  obtain ⟨by'',cy',dy,ey,ay⟩ := pentagonOutside bad bc cd de ea ab bd ce da eb ac by' cy
  obtain ⟨cz',dz',ez,az,bz⟩ := pentagonOutside bad cd de ea ab bc ce da eb ac bd cz dz
  have xy : x ≠ y := by rintro rfl; exact bad (square ab bc cy ax.symm ac bx')
  have xz : x ≠ z := by rintro rfl; exact bad (square ab bc cz ax.symm ac bx')
  have yz : y ≠ z := by rintro rfl; exact bad (square bc cd dz by'.symm bd cy')
  apply cycleFromList a [x,b,y,c,z,d,e] rfl (by simp)
  · simp [ax',ab.ne,ay,ac,az,da.symm,ea.ne.symm,bx'.symm,xy,cx.symm,xz,dx.symm,ex.symm,
      by'',bc.ne,bz,bd,eb.symm,cy'.symm,yz,dy.symm,ey.symm,cz',cd.ne,ce,dz'.symm,ez.symm,de.ne]
  · simp only [List.cons_append,List.nil_append,List.isChain_cons_cons]
    exact ⟨ax,bx.symm,by',cy.symm,cz,dz.symm,de,ea,by simp⟩

theorem fiveMarks (u : Fin 5 → ℕ) (small : ∀ i, u i ≤ 1)
    (miss : ∀ i, u i = 1 → u (next i) = 1 → u (next (next i)) ≠ 1) :
    ∑ i, u i ≤ 3 := by
  have m (i : Fin 5) : u i + u (next i) + u (next (next i)) ≤ 2 := by
    have := miss i
    have a := small i
    have b := small (next i)
    have c := small (next (next i))
    omega
  have e : ∑ i, u (next i) = ∑ i, u i :=
    (Equiv.ofBijective next (Finite.injective_iff_bijective.mp (next_injective 5))).sum_comp u
  have f : ∑ i, u (next (next i)) = ∑ i, u (next i) :=
    (Equiv.ofBijective next (Finite.injective_iff_bijective.mp (next_injective 5))).sum_comp
      (fun i => u (next i))
  have z := Finset.sum_le_sum (s := Finset.univ) (fun i _ => m i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, f, e] at z
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at z
  omega

theorem faceCharge {n : ℕ} (hn : 3 ≤ n) (v : Fin n → V)
    (adj : ∀ i, G.Adj (v i) (v (next i))) (red : ∀ i, v i ≠ v (next (next i)))
    (u : Fin n → ℕ) (bound : ∀ i, u i ≤ 1)
    (mark : ∀ i, u i = 1 → Mark G (v i) (v (next i)))
    (tri : n = 3 → ∀ i, u i = 0) (bad : ¬ HasCycle G 4) (bad8 : ¬ HasCycle G 8) :
    12 + (∑ i, u i) ≤ 3*n + (if n = 3 then n else 0) := by
  by_cases h : n = 3
  · subst n
    simp [tri rfl]
  by_cases h4 : n = 4
  · subst n
    exact (bad (square (adj 0) (adj 1) (adj 2) (adj 3) (red 0) (red 1))).elim
  by_cases h5 : n = 5
  · subst n
    have close : ∀ i : Fin 5, next (next (next (next (next i)))) = i := by decide
    have p : ∑ i, u i ≤ 3 := by
      apply fiveMarks u bound
      intro i a b c
      apply bad8
      have x := adj (next (next (next (next i))))
      have y := red (next (next (next i)))
      have z := red (next (next (next (next i))))
      rw [close i] at x y z
      exact pentagonDetour bad (adj i) (adj _) (adj _) (adj _) x (red i) (red _) (red _) y z
        (mark _ a) (mark _ b) (mark _ c)
    omega
  have m := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at m
  omega

end ErdosGyarfasPowerOfTwoCycles

#print axioms ErdosGyarfasPowerOfTwoCycles.pentagonOutside
#print axioms ErdosGyarfasPowerOfTwoCycles.pentagonDetour
#print axioms ErdosGyarfasPowerOfTwoCycles.fiveMarks
#print axioms ErdosGyarfasPowerOfTwoCycles.faceCharge

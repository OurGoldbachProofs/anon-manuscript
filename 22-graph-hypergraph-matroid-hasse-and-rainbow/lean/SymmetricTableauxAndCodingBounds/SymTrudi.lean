module

public import SymmetricTableauxAndCodingBounds.SymRows

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section

namespace SymmetricTableauxAndCodingBounds.Lattice

open Finset Paths
open scoped Classical

variable {m L k : ℕ} {R : Type*} [CommRing R]

variable {e : Bool} {p : Line m L} {a b : ℕ} {σ : Equiv.Perm (Fin k)}

def offset (i : Fin k) := k - (i.val+1)
def target (lam : Fin k → ℕ) (i : Fin k) := offset i + lam i
def width (lam : Fin k → ℕ) := k + ∑ i, lam i

lemma offset_anti : StrictAnti (offset (k := k)) := by
  intro i j h
  unfold offset
  omega

lemma target_anti {lam : Fin k → ℕ} (h : Antitone lam) : StrictAnti (target lam) := by
  intro i j g
  exact Nat.add_lt_add_of_lt_of_le (offset_anti g) (h g.le)

lemma target_bound (lam : Fin k → ℕ) (i : Fin k) : target lam i ≤ width lam := by
  have h := single_le_sum (f := lam) (fun _ _ => Nat.zero_le _) (mem_univ i)
  unfold width target offset
  omega

lemma visits_self (h : good e a b p) (t : Fin (m+1)) :
    visits e (toLex (t, p t)) p := by
  simp only [visits, ofLex_toLex, le_refl, true_and]
  unfold upper
  split
  · next g =>
    split
    · exact le_rfl
    · exact (h.2.2 ⟨t.val,g⟩).1
  · exact le_rfl

def separated (e : Bool) (P : Fin k → Line m L) : Prop :=
  ∀ i j, i < j → ∀ t, upper e (P j) t < P i t

lemma separated_avoids {P : Fin k → Line m L} (h : separated e P) :
    avoids (visits e) univ (σ,P) := by
  rintro v _ ⟨⟨i,j⟩, ne, hi, hj⟩
  change i ≠ j at ne
  change visits e v (P i) at hi
  change visits e v (P j) at hj
  rcases ne.lt_or_gt with l | l
  · exact (h i j l _).not_ge (hi.1.trans hj.2)
  · exact (h j i l _).not_ge (hj.1.trans hi.2)

variable {lam : Fin k → ℕ} {P : Fin k → Line m L}

lemma ordered_rows (goodP : ∀ i, good e (offset i) (target lam (σ i)) (P i))
    (avoid : avoids (visits e) univ (σ,P)) : separated e P := by
  intro i j hij
  have sep (t) (ht : P j t < P i t) : upper e (P j) t < P i t := by
    by_contra! h
    exact avoid (toLex (t, P i t)) (mem_univ _) ⟨(i,j),hij.ne,visits_self (goodP i) t, ht.le,h⟩
  have base (t) : P j t < P i t := by
    induction t using Fin.induction with
    | zero =>
      rw [Fin.lt_def, (goodP i).1, (goodP j).1]
      exact offset_anti hij
    | succ t ih =>
      have e1 := sep t.castSucc ih
      have a := (goodP i).2.2 t
      have b := (goodP j).2.2 t
      have not_eq : P j t.succ ≠ P i t.succ := by
        intro h
        have s := visits_self (goodP j) t.succ
        rw [h] at s
        exact avoid _ (mem_univ _) ⟨(i,j), hij.ne, visits_self (goodP i) t.succ,s⟩
      cases e
      · simp [upper] at e1
        exact lt_of_lt_of_le e1 a.1
      · have l := b.2 rfl
        have := a.1
        omega
  exact fun t => sep t (base t)

lemma id_perm (h : StrictMono σ) : σ = 1 := by
  have inv : StrictMono σ.symm := by
    intro i j hij
    exact h.lt_iff_lt.mp (by simpa using hij)
  ext i
  exact le_antisymm (by simpa using inv.id_le (σ i)) (h.id_le i)

lemma forced_match (hl : Antitone lam)
    (goodP : ∀ i, good e (offset i) (target lam (σ i)) (P i))
    (sep : separated e P) : σ = 1 := by
  apply id_perm
  intro i j h
  apply (target_anti hl).lt_iff_gt.mp
  rw [← (goodP i).2.1, ← (goodP j).2.1]
  exact lt_of_le_of_lt (visits_self (goodP j) (Fin.last m)).2 (sep i j h _)

/-- Shifted Gelfand–Tsetlin arrays. The coordinate in row i at time t is
the number of entries smaller than t plus k−1−i. With e true the rows
are the columns of the conjugate shape. -/
def filling (e : Bool) (lam : Fin k → ℕ) (P : Fin k → Line m L) : Prop :=
  (∀ i, good e (offset i) (target lam i) (P i)) ∧ separated e P

def generating (e : Bool) (lam : Fin k → ℕ) (x : Fin m → R) : R :=
  ∑ P : Fin k → Line m (width lam) with filling e lam P, ∏ i, mon x (P i)

def schur (lam : Fin k → ℕ) (x : Fin m → R) := generating false lam x
def conjugateSchur (lam : Fin k → ℕ) (x : Fin m → R) := generating true lam x

lemma index_entry (lam : Fin k → ℕ) (i j : Fin k) :
    (target lam i : ℤ) - offset j = (lam i : ℤ) - i.val + j.val := by
  unfold target offset
  omega

theorem lattice_determinant (e : Bool) (x : Fin m → R) (hl : Antitone lam) :
    (Matrix.of fun i j : Fin k => row e x ((lam i : ℤ) - i.val + j.val)).det =
      generating e lam x := by
  let l := width lam
  let w := fun (i j : Fin k) (p : Line m l) => weigh e x (offset i) (target lam j) p
  have mat : Matrix.of (fun i j : Fin k => row e x ((lam i : ℤ) - i.val + j.val)) =
      (Matrix.of fun i j => ∑ p, w i j p).transpose := by
    ext i j
    exact ((row_translate e x (offset j) (target lam i) (target_bound lam i)).trans
      (congrArg (row e x) (index_entry lam i j))).symm
  rw [mat, Matrix.det_transpose, lgv (latticeSwitch e x offset (target lam) l),
    sum_filter, Fintype.sum_prod_type, sum_eq_single_of_mem 1 (mem_univ _)]
  · unfold generating
    rw [sum_filter]
    refine sum_congr rfl fun P _ => ?_
    by_cases g : ∀ i, good e (offset i) (target lam i) (P i)
    · have equiv : avoids (visits e) univ ((1 : Equiv.Perm (Fin k)),P) ↔ separated e P :=
        ⟨ordered_rows (σ := 1) (lam := lam) g, separated_avoids⟩
      simp [equiv, signed, weigh, g, filling]
    · obtain ⟨i,hi⟩ := not_forall.mp g
      have z : (∏ j, w j j (P j)) = 0 :=
        prod_eq_zero (mem_univ i) (ite_eq_right hi)
      have hf : ¬filling e lam P := fun h => hi (h.1 i)
      simp [signed, hf, show (∏ j, weigh e x (offset j) (target lam j) (P j)) = 0 from z]
  · intro τ _ ht
    refine sum_eq_zero fun P _ => ?_
    split
    · next av =>
      by_cases g : ∀ i, good e (offset i) (target lam (τ i)) (P i)
      · exact (ht (forced_match hl g (ordered_rows g av))).elim
      obtain ⟨i,hi⟩ := not_forall.mp g
      exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) (ite_eq_right hi))
    · rfl

theorem jacobi_trudi (x : Fin m → R) (hl : Antitone lam) :
    schur lam x =
    (Matrix.of fun i j : Fin k => complete x ((lam i : ℤ) - i.val + j.val)).det :=
  (lattice_determinant false x hl).symm

theorem dual_jacobi_trudi (x : Fin m → R) (hl : Antitone lam) :
    conjugateSchur lam x =
    (Matrix.of fun i j : Fin k => elementary x ((lam i : ℤ) - i.val + j.val)).det :=
  (lattice_determinant true x hl).symm

theorem empty_schur (x : Fin m → R) (lam : Fin 0 → ℕ) :
    schur lam x = 1 := by
  rw [jacobi_trudi x (fun i => Fin.elim0 i), Matrix.det_isEmpty]

end SymmetricTableauxAndCodingBounds.Lattice

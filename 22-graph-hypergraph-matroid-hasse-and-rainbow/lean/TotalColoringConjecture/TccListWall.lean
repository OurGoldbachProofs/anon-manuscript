import TotalColoringConjecture.TccNoel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TotalColoringConjecture

variable {v : Site → ℕ} {e : Site → Site → ℕ}

structure Attempt (v : Site → ℕ) (e : Site → Site → ℕ) : Prop extends Proper noel v e where
  vh : ∀ x, v x ≠ x.1.val ∧ v x < 5
  eh : ∀ ⦃x y⦄, noel.Adj x y → e x y ≠ omitted x.1 y.1 ∧ e x y < 5

theorem Attempt.localEdge (t : Attempt v e) {i : Fin 4} {p : Site} (pi : p.1 = i)
    {j : Fin 4} (q : noel.Adj p (port i j)) :
    e p (port i j) ≠ i.val ∧ e p (port i j) < 5 ∧ v (port i j) ≠ e p (port i j) := by
  have a := t.eh q
  change e p _ ≠ omitted p.1 i ∧ _ at a
  rw [pi,show omitted i i = i.val by simp [omitted]] at a
  exact ⟨a.1,a.2,fun g => t.inc q.symm (g.trans (t.sym q))⟩

theorem Attempt.row (t : Attempt v e) {i j k l : Fin 4} {p : Site} (pi : p.1 = i)
    (a : noel.Adj p (port i j)) (b : noel.Adj p (port i k)) (c : noel.Adj p (port i l))
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) (r : v (port i j) = v (port i k)) :
    v (port i j) = e p (port i l) := by
  obtain ⟨qa,ra,ua⟩ := t.localEdge pi a
  obtain ⟨qb,rb,ub⟩ := t.localEdge pi b
  obtain ⟨qc,rc,_⟩ := t.localEdge pi c
  have d := t.vh p
  rw [pi] at d
  have z := t.vh (port i j)
  have h := fiveCover (by omega : i.val < 5) d.2 ra rb rc z.2 d.1.symm qa.symm qb.symm qc.symm
    (t.inc a) (t.inc b) (t.inc c)
    (fun g => jk (portInj (t.inj a b g))) (fun g => jl (portInj (t.inj a c g)))
    (fun g => kl (portInj (t.inj b c g)))
  exact (((h.resolve_left z.1).resolve_left (t.vert a).symm).resolve_left ua).resolve_left
    (fun g => ub (r.symm.trans g))

theorem Attempt.distinct (t : Attempt v e) {i j k l : Fin 4}
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    v (port i j) ≠ v (port i k) := by
  intro r
  have a : noel.Adj (first i) (port i l) := (ports i l il).1
  have b : noel.Adj (second i) (port i l) := (ports i l il).2.1
  have u := t.row (p := first i) rfl (ports _ _ ij).1 (ports _ _ ik).1 a jk jl kl r
  have w := t.row (p := second i) rfl (ports _ _ ij).2.1 (ports _ _ ik).2.1 b jk jl kl r
  have p := t.inj a.symm b.symm (((t.sym a).symm.trans u.symm).trans (w.trans (t.sym b)))
  have q : i.val = 4 := congrArg (fun x : Site => x.2.val) p
  omega

theorem Attempt.privateEqual (t : Attempt v e) (i : Fin 4) : v (first i) = v (second i) := by
  obtain ⟨j,k,l,ij,ik,il,jk,jl,kl⟩ :=
    (by decide +kernel : ∀ a : Fin 4, ∃ b c d : Fin 4,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) i
  by_contra u
  have a := t.vh (first i)
  have b := t.vh (second i)
  have c := t.vh (port i j)
  have d := t.vh (port i k)
  have z := t.vh (port i l)
  have h := fiveCover (by omega : i.val < 5) a.2 b.2 c.2 d.2 z.2
    a.1.symm b.1.symm c.1.symm d.1.symm u (t.vert (ports _ _ ij).1)
    (t.vert (ports _ _ ik).1) (t.vert (ports _ _ ij).2.1) (t.vert (ports _ _ ik).2.1)
    (t.distinct ij ik il jk jl kl)
  exact (t.distinct il ik ij kl.symm jl.symm jk.symm)
    ((((h.resolve_left z.1).resolve_left (t.vert (ports _ _ il).1).symm).resolve_left
      (t.vert (ports _ _ il).2.1).symm).resolve_left (t.distinct il ij ik jl.symm kl.symm jk))

theorem Attempt.cross (t : Attempt v e) {i j : Fin 4} (h : i ≠ j) :
    e (port i j) (port j i) = i.val ∨ e (port i j) (port j i) = v (first i) := by
  have a : noel.Adj (first i) (port i j) := (ports _ _ h).1
  have b : noel.Adj (second i) (port i j) := (ports _ _ h).2.1
  have c : noel.Adj (port i j) (port j i) := (ports _ _ h).2.2
  have u := t.localEdge (i := i) rfl a
  have w := t.localEdge (i := i) rfl b
  have p := t.vh (first i)
  have q := t.vh (port i j)
  have m : v (first i) ≠ e (second i) (port i j) := by
    rw [t.privateEqual i]; exact t.inc b
  have g : e (first i) (port i j) ≠ e (second i) (port i j) := by
    intro r
    rw [t.sym a,t.sym b] at r
    have y := t.inj a.symm b.symm r
    have : i.val = 4 := congrArg (fun x : Site => x.2.val) y
    omega
  have l := fiveCover (by omega : i.val < 5) p.2 q.2 u.2.1 w.2.1 (t.eh c).2 p.1.symm
    q.1.symm u.1.symm w.1.symm (t.vert a) (t.inc a) m u.2.2 w.2.2 g
  rcases l with r|r|r|r|r
  · exact .inl r
  · exact .inr r
  · exact (t.inc c r.symm).elim
  · have y := t.inj c a.symm (r.trans (t.sym a))
    exact (h (congrArg Prod.fst y.symm)).elim
  · have y := t.inj c b.symm (r.trans (t.sym b))
    exact (h (congrArg Prod.fst y.symm)).elim

def fits (i j : Fin 4) (a b : Fin 5) : Prop :=
  ∃ z : Fin 5, z.val ≠ omitted i j ∧ (z.val = i.val ∨ z = a) ∧ (z.val = j.val ∨ z = b)

instance fitsDec (i j : Fin 4) (a b : Fin 5) : Decidable (fits i j a b) := by
  unfold fits
  infer_instance

theorem exhaustion : ∀ a b c d : Fin 5, fits 0 1 a b → fits 0 2 a c → fits 0 3 a d →
    fits 1 2 b c → fits 1 3 b d → fits 2 3 c d → False := by decide +kernel

theorem noelBad : ¬ FromLists noel noelLists := by
  rintro ⟨v,e,p,a,b⟩
  have t : Attempt v e := by
    refine ⟨p,?_,?_⟩
    · intro x
      exact ⟨(Finset.mem_erase.mp (a x)).1, Finset.mem_range.mp (Finset.mem_erase.mp (a x)).2⟩
    intro x y h
    exact ⟨(Finset.mem_erase.mp (b h)).1,Finset.mem_range.mp (Finset.mem_erase.mp (b h)).2⟩
  let s := fun i => (⟨v (first i),(t.vh _).2⟩ : Fin 5)
  have q : ∀ i j, i ≠ j → fits i j (s i) (s j) := by
    intro i j h
    have m : noel.Adj (port i j) (port j i) := (ports _ _ h).2.2
    have r := t.cross h.symm
    rw [← t.sym m] at r
    exact ⟨⟨_,(t.eh m).2⟩,(t.eh m).1,(t.cross h).imp_right Fin.ext,r.imp_right Fin.ext⟩
  exact exhaustion (s 0) (s 1) (s 2) (s 3) (q _ _ (by decide)) (q _ _ (by decide))
    (q _ _ (by decide)) (q _ _ (by decide)) (q _ _ (by decide)) (q _ _ (by decide))

theorem listSeparation : Exact noel 4 ∧ ¬ Choosable noel 4 :=
  ⟨noelExact,fun h => noelBad (h noelLists)⟩

end TotalColoringConjecture

import CernySynchronizingAndSpectralDescentSystems.CsaRouting

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CernySynchronizingAndSpectralDescentSystems

theorem sign_xor (i j : Bool) :
    signBit i = signBit j * signBit (i ^^ j) := by
  cases i <;> cases j <;> decide

variable {Q L G : Type}

theorem group_routes [Group G] {A : DFA G L} {D : ℕ}
    (diam : ∀ g : G, ∃ w, List.length w ≤ D ∧ ∀ x, act A w x = g*x) :
    ∃ R : Routes A G D, ∀ g x, act A (R.word g) x = g*x := by
  classical
  choose f hf hact using diam
  let W : G → List L := fun g => if g = 1 then [] else f g
  have eval (g x : G) : act A (W g) x = g*x := by
    unfold W
    split
    · subst g; simp [act]
    · exact hact g x
  let R : Routes A G D := {
    word := W
    idle := ⟨1,by simp [W]⟩
    short := fun i => by unfold W; split; exact Nat.zero_le _; exact hf i
    cover := fun x => by
      simp only [eval]
      exact (Equiv.mulRight x).bijective }
  exact ⟨R,eval⟩

theorem group_sign_bound [Group G] [Fintype G] [DecidableEq G]
    {A : DFA G L} (h : IsSynchronizing A) (hn : 2 ≤ Fintype.card G)
    (D : ℕ) (hd : 2*D ≤ Fintype.card G)
    (diam : ∀ g : G, ∃ w, List.length w ≤ D ∧ ∀ x, act A w x = g*x)
    (χ : G → Bool) (hm : ∀ g x, χ (g*x) = (χ g ^^ χ x)) (hg : ∃ g, χ g = true)
    (b : L) (hb : ∑ x, signBit (χ (A.step b x)) ≠ 0) : CernyBound A := by
  obtain ⟨R,eval⟩ := group_routes diam
  refine signed_bound R h hn hd χ χ ?_ ?_ b hb
  · obtain ⟨g,hg⟩ := hg
    have hflip (x : G) : signBit (χ (g*x)) = -signBit (χ x) := by
      rw [hm,hg]
      cases χ x <;> decide
    have hs := Equiv.sum_comp (Equiv.mulLeft g) (fun x => signBit (χ x))
    change ∑ x, signBit (χ (g*x)) = ∑ x, signBit (χ x) at hs
    simp only [hflip, Finset.sum_neg_distrib] at hs
    omega
  · intro i x
    rw [eval,hm]
    exact sign_xor _ _

variable {A : DFA Q L}

def lap (a : L) {m : ℕ} (i : Fin m) := List.replicate i.val a

def crossing (a d : L) {m : ℕ} (z : Bool × Fin m) : List L :=
  if z.1 then d :: lap a z.2 else lap a z.2

theorem lap_color (e : Q → Bool) (a : L) (ha : ∀ x, e (A.step a x) = e x)
    (k : ℕ) (x : Q) : e (act A (List.replicate k a) x) = e x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,act_cons,ih,ha]

theorem two_cycles_bound [Fintype Q] [DecidableEq Q] (h : IsSynchronizing A)
    (m : ℕ) (hp : 0 < m) (hn : Fintype.card Q = 2*m)
    (e : Q → Bool) (a d b : L) (ha : ∀ x, e (A.step a x) = e x)
    (hc : ∀ x, Function.Injective (fun i : Fin m => act A (lap a i) x))
    (hd : ∀ x, e (A.step d x) = !(e x))
    (hb : ∑ x, signBit (e (A.step b x)) ≠ 0) : CernyBound A := by
  have color (z : Bool × Fin m) (x : Q) :
      e (act A (crossing a d z) x) = (z.1 ^^ e x) := by
    rcases z with ⟨j,i⟩
    cases j <;> simp [crossing,lap,act_cons,lap_color e a ha,hd]
  have inj (x : Q) : Function.Injective (fun z : Bool × Fin m => act A (crossing a d z) x) := by
    rintro ⟨j,i⟩ ⟨k,l⟩ he
    have eq := congrArg e he
    change e (act A (crossing a d (j,i)) x) = e (act A (crossing a d (k,l)) x) at eq
    rw [color,color] at eq
    have hj : j = k := by
      change (j ^^ e x) = (k ^^ e x) at eq
      revert eq
      cases j <;> cases k <;> cases e x <;> decide
    subst k
    cases j
    · exact Prod.ext rfl (hc x he)
    · exact Prod.ext rfl (hc (A.step d x) he)
  let R : Routes A (Bool × Fin m) m := {
    word := crossing a d
    idle := ⟨(false,⟨0,hp⟩),rfl⟩
    short := by
      rintro ⟨j,i⟩
      cases j <;> simp [crossing,lap]
    cover := fun x => (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨inj x, by simp [Fintype.card_prod,hn]⟩ }
  refine signed_bound R h (by omega) (by omega) e Prod.fst ?_ ?_ b hb
  · simp [Fintype.sum_prod_type, signBit]
  · intro z x
    change signBit z.1 = signBit (e x) * signBit (e (act A (crossing a d z) x))
    rw [color]
    exact sign_xor _ _

end CernySynchronizingAndSpectralDescentSystems

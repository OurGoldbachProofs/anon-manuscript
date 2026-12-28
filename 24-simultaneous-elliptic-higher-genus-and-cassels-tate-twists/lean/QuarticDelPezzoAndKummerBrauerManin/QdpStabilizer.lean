module
public import QuarticDelPezzoAndKummerBrauerManin.QdpCocycles

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

variable {G : Type} [Group G] [Fintype G] {A : Action G} {z : Chain G}

omit [Fintype G] in
theorem Cocycle.identity (hz : Cocycle A z) (i : Slot) : z 1 i = 0 := by
  have h := hz.comp 1 1 i
  rw [one_mul, A.perm_one, A.sign_one, one_mul] at h
  omega

theorem Cocycle.loop (hz : Cocycle A z) (i : Slot) (g : G)
    (hp : A.p g i = i) (hs : A.s g i = 1) : z g i = 0 := by
  have steps : ∀ n : ℕ, A.p (g^n) i = i ∧ z (g^n) i = n * z g i := by
    intro n
    induction n with
    | zero => simp [A.perm_one, hz.identity]
    | succ n ih =>
      rw [pow_succ', A.perm, hz.comp, ih.1, hp, hs, ih.2]
      push_cast
      exact ⟨rfl, by ring⟩
  have h := (steps (orderOf g)).2
  rw [pow_orderOf_eq_one, hz.identity] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast (orderOf_pos g).ne')

theorem Cocycle.reflections (hz : Cocycle A z) (i : Slot) (g h : G)
    (p : A.p g i = i) (q : A.p h i = i) (s : A.s g i = -1)
    (t : A.s h i = -1) : z g i = z h i := by
  have e := hz.loop i (g*h) (by rw [A.perm, q, p]) (by rw [A.twist, q, s, t]; norm_num)
  rw [hz.comp, q, s] at e
  omega

noncomputable def seed (A : Action G) (z : Chain G) (i : Slot) : ℤ := by
  classical
  exact if h : A.Active i then z (Classical.choose h) i else 0

theorem Cocycle.seed_eq (hz : Cocycle A z) (i : Slot) (g : G)
    (hp : A.p g i = i) : seed A z i = A.s g i * seed A z i + 2*z g i := by
  rcases A.unit g i with hs | hs
  · rw [hz.loop i g hp hs, hs]; ring
  · have h : A.Active i := ⟨g,hp,hs⟩
    rw [seed, dite_eq_left h, hz.reflections i (Classical.choose h) g
      (Classical.choose_spec h).1 hp (Classical.choose_spec h).2 hs, hs]
    ring

end Qdp

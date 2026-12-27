import TotalColoringConjecture.TccListWall
import TotalColoringConjecture.TccMad

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TotalColoringConjecture

variable {V : Type*} {G : SimpleGraph V} {k l : ℕ}

noncomputable def totalNumber (G : SimpleGraph V) : ℕ := sInf {k | Total G k}
noncomputable def listNumber (G : SimpleGraph V) : ℕ := sInf {k | Choosable G k}

theorem Exact.value (p : Exact G k) : totalNumber G = k := by
  have h : {n | Total G n}.Nonempty := ⟨k,p.1⟩
  exact le_antisymm (Nat.sInf_le (s := {n | Total G n}) p.1) (p.2 _ (Nat.sInf_mem h))

theorem Choosable.more (h : Choosable G k) (q : k ≤ l) : Choosable G l := by
  intro L
  exact h ⟨L.vert,L.edge,L.sym,fun x => q.trans (L.vs x),fun x y => q.trans (L.es x y)⟩

variable [Fintype V]

theorem universalLists (h : ∀ x, deg G x ≤ k) : Choosable G (2*k+1) := by
  apply eliminate (by omega)
  rintro H s ⟨x,y,q⟩
  have := (deg_mono s x).trans (h x)
  have := (deg_mono s y).trans (h y)
  exact ⟨x,y,q,by omega,by omega⟩

theorem listAttained (G : SimpleGraph V) : Choosable G (listNumber G) := by
  classical
  have p : {n | Choosable G n}.Nonempty :=
    ⟨_,universalLists (G := G) (k := G.maxDegree) fun x => by
      rw [deg_eq]; exact G.degree_le_maxDegree x⟩
  exact Nat.sInf_mem p

theorem totalExact (G : SimpleGraph V) : Exact G (totalNumber G) := by
  have p : {n | Total G n}.Nonempty := ⟨_,(listAttained G).total⟩
  exact ⟨Nat.sInf_mem p,fun _ t => Nat.sInf_le (s := {n | Total G n}) t⟩

theorem noelStrict : totalNumber noel = 4 ∧ totalNumber noel < listNumber noel ∧
    listNumber noel ≤ 7 := by
  rw [noelExact.value]
  have p : Choosable noel 7 := universalLists (k := 3) fun x => (noelCubic x).le
  exact ⟨rfl,lt_of_not_ge (fun r => noelBad (((listAttained noel).more r) noelLists)),
    Nat.sInf_le (s := {n | Choosable noel n}) p⟩

theorem lowSide {S : V → Prop} (p : Stable G S) (h : Stable G (fun x => ¬S x))
    (d : ∀ x, deg G x ≤ k) (l : ∀ x, ¬ S x → deg G x < k) : Total G (k+1) := by
  classical
  have a : Split G (fun x => decide (S x)) := by
    intro x y q
    by_cases t : S x
    · simp [t,p q t]
    have b : S y := Classical.byContradiction (h q t)
    simp [t,b]
  obtain ⟨e,r,u⟩ := konig a d
  have c : ∀ x, ∃ i, (S x → i = k) ∧ (¬ S x → i < k ∧ ∀ y, G.Adj x y → i ≠ e x y) := by
    intro x
    by_cases t : S x
    · exact ⟨k,fun _ => rfl,fun q => (q t).elim⟩
    obtain ⟨i,b,w⟩ := chooseOutside (Finset.range k) (avoid G x (e x))
      (by rw [Finset.card_range]; exact (forbid _ _ _).trans_lt (l x t))
    exact ⟨i,fun q => (t q).elim,fun _ => ⟨Finset.mem_range.mp b,fun _ q => skip w q⟩⟩
  choose v b using c
  refine ⟨v,e,⟨r.sym,?_,?_,r.inj⟩,?_,fun q => Nat.lt_succ_of_lt (u q)⟩
  · intro x y q
    by_cases t : S x
    · rw [(b x).1 t]
      exact ((b y).2 (p q t)).1.ne'
    rw [(b y).1 (Classical.byContradiction (h q t))]
    exact ((b x).2 t).1.ne
  · intro x y q
    by_cases t : S x
    · rw [(b x).1 t]; exact (u q).ne'
    exact ((b x).2 t).2 _ q
  intro x
  by_cases t : S x
  · rw [(b x).1 t]; omega
  exact Nat.lt_succ_of_lt ((b x).2 t).1

theorem independentHigh (d : ∀ x, deg G x ≤ k) (hk : 2 ≤ k)
    (p : Stable G (fun x => k < 2 * deg G x)) : Total G (k+1) := by
  classical
  by_contra hn
  obtain ⟨H,a,t,u⟩ := minimalFailure (fun J => Total J (k+1)) hn
  let S := fun x => k < 2 * deg G x
  have l : Stable H (fun x => ¬S x) := by
    intro x y q m n
    unfold S at m n
    obtain ⟨v,e,b⟩ := u _ (cut_lt q)
    let R : Lists V (k+1) := ⟨fun _ => Finset.range (k+1),fun _ _ => Finset.range (k+1),
      fun _ _ => rfl,fun _ => by simp,fun _ _ => by simp⟩
    have := deg_mono a x
    have := deg_mono a y
    have z : FromLists (cut H x y) R := ⟨v,e,b.toProper,fun _ => Finset.mem_range.mpr (b.vb _),
      fun _ _ r => Finset.mem_range.mpr (b.eb r)⟩
    obtain ⟨f,g,w,s,j⟩ := restore q (by omega) (by omega) z
    exact t ⟨f,g,w,fun _ => Finset.mem_range.mp (s _),fun r => Finset.mem_range.mp (j r)⟩
  apply t
  apply lowSide (S := S) (fun _ _ q => p (a q)) l (fun x => (deg_mono a x).trans (d x))
  intro x c
  unfold S at c
  have := deg_mono a x
  omega

theorem sixIndependent [Nonempty V] [DecidableRel G.Adj] (d : G.maxDegree = 6)
    (h : ∀ ⦃x y⦄, G.Adj x y → G.degree x ≤ 3 ∨ G.degree y ≤ 3) :
    Exact G 7 := by
  refine ⟨independentHigh (k := 6) ?_ (by decide) ?_,fun _ t => by simpa [d] using t.lower⟩
  · intro x; rw [deg_eq,← d]; exact G.degree_le_maxDegree x
  intro x y q
  have := h q
  simp only [deg_eq]
  omega

end TotalColoringConjecture

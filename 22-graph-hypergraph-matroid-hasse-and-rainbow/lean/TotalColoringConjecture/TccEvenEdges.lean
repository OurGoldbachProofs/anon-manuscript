import TotalColoringConjecture.TccSubcubic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TotalColoringConjecture

variable {V : Type*} {G H : SimpleGraph V} {s : V → Bool}
    {L : V → V → Finset ℕ} {n : ℕ} {f : ℕ → V}

def EdgeLists (H : SimpleGraph V) (L : V → V → Finset ℕ) : Prop :=
  ∃ e, EdgeProper H e ∧ ∀ ⦃x y⦄, H.Adj x y → e x y ∈ L x y

theorem Chain.parity (p : Chain H n f) (b : Split H s) (w : Wrap H f n) : n%2 = 1 := by
  have a : ∀ i ≤ n, i%2 = 0 → s (f i) = s (f 0) := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi u
      by_cases r : i = 0
      · rw [r]
      have c := ih (i-2) (by omega) (by omega) (by omega)
      have x := b (p.adj (i-2) (by omega))
      have y := b (p.adj (i-1) (by omega))
      rw [show i-2+1 = i-1 by omega] at x
      rw [show i-1+1 = i by omega] at y
      rw [c] at x
      exact (by decide : ∀ a b c : Bool, a ≠ b → b ≠ c → c = a) _ _ _ x y
  have : n%2 ≠ 0 := fun t => b w.2 (a n le_rfl t)
  omega

theorem Chain.edgeSequence (h : Chain H n f) (b : Split H s)
    (q : ∀ x y, H.Adj x y → 2 ≤ (L x y).card) :
    ∃ e : ℕ → ℕ, ∀ i j, Step n (Wrap H f n) i j → e i ∈ L (f i) (f j) ∧ e i ≠ e j := by
  classical
  let R := fun i => if i < n then L (f i) (f (i+1)) else
    if Wrap H f n then L (f n) (f 0) else Finset.range 2
  have t : ∀ i ≤ n, 2 ≤ (R i).card := by
    intro i _
    unfold R
    split
    · exact q _ _ (h.adj _ (by assumption))
    split
    · rename_i r; exact q _ _ r.2
    · simp
  obtain ⟨e,z,w⟩ : ∃ e, Line R n e ∧ (Wrap H f n → e n ≠ e 0) := by
    by_cases a : Wrap H f n
    · obtain ⟨e,u,v⟩ := evenLists t (h.parity b a)
      exact ⟨e,u,fun _ => v⟩
    obtain ⟨x,hx,_⟩ := other (t 0 (by omega)) 0
    obtain ⟨e,u,_⟩ := pathLists hx (n := n) (fun i _ c => t i c)
    exact ⟨e,u,fun r => (a r).elim⟩
  refine ⟨e,?_⟩
  rintro i j (⟨hi,rfl⟩|⟨a,hi,rfl⟩)
  · exact ⟨by simpa [R,hi] using z.1 i hi.le,z.2 i hi⟩
  subst i
  exact ⟨by simpa [R,a] using z.1 n le_rfl,w a⟩

variable [Fintype V]

theorem edgeTwoLists (b : Split G s) (d : ∀ x, deg G x ≤ 2)
    (a : ∀ x y, L x y = L y x) (q : ∀ x y, G.Adj x y → 2 ≤ (L x y).card) :
    EdgeLists G L := by
  classical
  by_contra hn
  obtain ⟨H,sub,z,ih⟩ := minimalFailure (fun J => EdgeLists J L) hn
  apply z
  by_cases t : ∃ x y, H.Adj x y
  case neg =>
    push Not at t
    exact ⟨fun _ _ => 0,⟨fun _ => rfl,fun h => (t _ _ h).elim⟩,fun _ _ h => (t _ _ h).elim⟩
  obtain ⟨n,f,p,h,m⟩ := longest t
  let S := Inside n f
  have dh : ∀ x, deg H x ≤ 2 := fun x => (deg_mono sub x).trans (d x)
  have c : ∀ {x y}, S x → H.Adj x y → S y := fun u r => h.closed dh m u r
  obtain ⟨g,r,v⟩ := ih (outside H S) (lt_of_le_not_ge (fun _ _ l => l.1) fun j =>
      (j (h.adj 0 p)).2.1 ⟨0,Nat.zero_le _,rfl⟩)
  obtain ⟨e,u⟩ := h.edgeSequence (s := s) (fun _ _ l => b (sub l)) (fun x y l => q x y (sub l))
  have pos : ∀ x, ∃ i, S x → i ≤ n ∧ f i = x := by
    intro x
    by_cases hx : S x
    · obtain ⟨i,k⟩ := hx
      exact ⟨i,fun _ => k⟩
    exact ⟨0,fun t => (hx t).elim⟩
  choose j hj using pos
  let B := Wrap H f n
  have step : ∀ {x y}, S x → H.Adj x y →
      Step n B (j x) (j y) ∨ Step n B (j y) (j x) := by
    intro x y w l
    have i := hj x w
    have k := hj y (c w l)
    exact h.steps dh i.1 k.1 (by rwa [i.2,k.2])
  have len : B → 2 ≤ n := And.left
  let E := fun x y => link n B e (j x) (j y)
  have localE : ∀ {x y}, S x → H.Adj x y → E x y = E y x ∧ E x y ∈ L x y := by
    intro x y w l
    have i := (hj x w).2
    have k := (hj y (c w l)).2
    unfold E
    rcases step w l with h'|h'
    · rw [(stepLink len h' e).1,(stepLink len h' e).2]
      exact ⟨rfl,by simpa only [i,k] using (u _ _ h').1⟩
    rw [(stepLink len h' e).1,(stepLink len h' e).2,a x y]
    exact ⟨rfl,by simpa only [i,k] using (u _ _ h').1⟩
  have out : ∀ {x y}, ¬S x → H.Adj x y → (outside H S).Adj x y :=
    fun w l => ⟨l,w,fun t => w (c t l.symm)⟩
  refine ⟨fun x y => if S x then E x y else g x y,⟨?_,?_⟩,?_⟩
  · intro x y l
    by_cases w : S x
    · simpa [w,c w l] using (localE w l).1
    simpa [w,(out w l).2.2] using r.sym (out w l)
  · intro x y z l k eq
    split at eq
    case isFalse w => exact r.inj (out w l) (out w k) eq
    rename_i w
    have ij : j y = j z := by
      unfold E at eq
      rcases step w l with h'|h' <;> rcases step w k with k'|k'
      · unfold Step at *; omega
      · rw [(stepLink len h' e).1,(stepLink len k' e).2] at eq
        exact ((u _ _ k').2 eq.symm).elim
      · rw [(stepLink len h' e).2,(stepLink len k' e).1] at eq
        exact ((u _ _ h').2 eq).elim
      · unfold Step at *; omega
    exact (hj y (c w l)).2.symm.trans ((congrArg f ij).trans (hj z (c w k)).2)
  intro x y l
  dsimp only
  split
  · exact (localE (by assumption) l).2
  · exact v (out (by assumption) l)

end TotalColoringConjecture

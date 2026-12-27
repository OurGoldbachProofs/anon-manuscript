import TotalColoringConjecture.TccLongest

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TotalColoringConjecture

variable {V : Type*} {G H : SimpleGraph V} {D n : ℕ} {L : V → Finset ℕ}

def Residual (H : SimpleGraph V) (D : ℕ) (L : V → Finset ℕ) : Prop :=
  ∃ v e, Proper H v e ∧ (∀ x, v x = D+1 ∨ v x ∈ L x) ∧
    ∀ ⦃x y⦄, H.Adj x y → e x y = D ∨ e x y = D+1 ∨ (e x y ∈ L x ∧ e x y ∈ L y)

def outside (H : SimpleGraph V) (S : V → Prop) : SimpleGraph V where
  Adj x y := H.Adj x y ∧ ¬ S x ∧ ¬ S y
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem combine {S : V → Prop} (t : Residual (outside H S) D L)
    (c : ∀ ⦃x y⦄, S x → H.Adj x y → S y)
    (u : V → ℕ) (f : V → V → ℕ)
    (a : ∀ x, S x → u x = D+1 ∨ u x ∈ L x)
    (b : ∀ x y, S x → H.Adj x y → f x y = f y x ∧ u x ≠ u y ∧ u x ≠ f x y ∧
      (f x y = D ∨ f x y = D+1 ∨ (f x y ∈ L x ∧ f x y ∈ L y)))
    (i : ∀ x y z, S x → H.Adj x y → H.Adj x z → f x y = f x z → y = z) :
    Residual H D L := by
  classical
  obtain ⟨v,e,p,q,r⟩ := t
  have o : ∀ ⦃x y⦄, ¬S x → H.Adj x y → (outside H S).Adj x y :=
    fun _ _ h j => ⟨j,h,fun w => h (c w j.symm)⟩
  refine ⟨fun x => if S x then u x else v x,fun x y => if S x then f x y else e x y,
    ⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro x y h
    by_cases j : S x
    · simpa [j,c j h] using (b x y j h).1
    · simpa [j,(o j h).2.2] using p.sym (o j h)
  · intro x y h
    by_cases j : S x
    · simpa [j,c j h] using (b x y j h).2.1
    · simpa [j,(o j h).2.2] using p.vert (o j h)
  · intro x y h
    split
    · exact (b x y (by assumption) h).2.2.1
    · exact p.inc (o (by assumption) h)
  · intro x y z h k w
    split at w
    · exact i x y z (by assumption) h k w
    · exact p.inj (o (by assumption) h) (o (by assumption) k) w
  · intro x
    dsimp only
    split
    · exact a x (by assumption)
    · exact q x
  intro x y h
  dsimp only
  split
  · exact (b x y (by assumption) h).2.2.2
  · exact r (o (by assumption) h)

variable [Fintype V]

theorem degPos {x y : V} (h : H.Adj x y) : 0 < deg H x :=
  Finset.card_pos.mpr ⟨y,memnb.mpr h⟩

theorem restoreChain {f : ℕ → V} (h : Chain H n f) (p : 1 ≤ n)
    (maximal : ¬ ∃ g, Chain H (n+1) g)
    (d : ∀ x, deg H x ≤ 2) (s : ∀ x, deg H x ≤ (L x).card)
    (b : ∀ x c, c ∈ L x → c < D)
    (w : ∀ x y, H.Adj x y → 2 ≤ deg H x → 2 ≤ deg H y → ∃ c ∈ L x, c ∈ L y)
    (t : Residual (outside H (Inside n f)) D L) : Residual H D L := by
  classical
  have wrap : Wrap H f n → 2 ≤ (L (f 0)).card ∧ 2 ≤ (L (f n)).card ∧
      ∃ r ∈ L (f n), r ∈ L (f 0) := by
    rintro ⟨z,e⟩
    have a := twoNbr e.symm (h.adj 0 p) (fun q => by
      have := h.inj le_rfl p q
      omega)
    have u : H.Adj (f n) (f (n-1)) := by
      simpa [Nat.sub_add_cancel p] using (h.adj (n-1) (by omega)).symm
    have g := twoNbr e u (fun q => by
      have := h.inj (by omega) (by omega) q
      omega)
    exact ⟨a.trans (s _),g.trans (s _),w _ _ e g a⟩
  obtain ⟨v,e,r⟩ := makeStrip (D := D) (L := fun i => L (f i)) p
    (fun _ a z => (h.internal a z).1.trans (s _)) (fun i => b (f i))
    ((degPos (h.adj 0 p)).trans_le (s _)) wrap
  have pos : ∀ x, ∃ i, Inside n f x → i ≤ n ∧ f i = x := by
    intro x
    by_cases a : Inside n f x
    · obtain ⟨i,q⟩ := a
      exact ⟨i,fun _ => q⟩
    exact ⟨0,fun q => (a q).elim⟩
  choose j hj using pos
  have closed : ∀ {x y}, Inside n f x → H.Adj x y → Inside n f y := fun p q => h.closed d maximal p q
  have step : ∀ {x y}, Inside n f x → H.Adj x y →
      Step n (Wrap H f n) (j x) (j y) ∨ Step n (Wrap H f n) (j y) (j x) := by
    intro x y u q
    have a := hj x u
    have l := hj y (closed u q)
    exact h.steps d a.1 l.1 (by rwa [a.2,l.2])
  have len : Wrap H f n → 2 ≤ n := And.left
  apply combine t (fun _ _ => closed) (fun x => v (j x))
    (fun x y => link n (Wrap H f n) e (j x) (j y))
  · intro x u
    have a := r.vertex (j x) (hj x u).1
    rwa [(hj x u).2] at a
  · intro x y u q
    have a := linkProper len r (step u q)
    unfold Allowed at a
    dsimp only at a
    rwa [(hj x u).2,(hj y (closed u q)).2] at a
  intro x y z u q k g
  have a := linkInj len r (step u q) (step u k) g
  exact (hj y (closed u q)).2.symm.trans ((congrArg f a).trans (hj z (closed u k)).2)

theorem residual (d : ∀ x, deg G x ≤ 2) (s : ∀ x, deg G x ≤ (L x).card)
    (b : ∀ x c, c ∈ L x → c < D)
    (w : ∀ x y, G.Adj x y → 2 ≤ deg G x → 2 ≤ deg G y → ∃ c ∈ L x, c ∈ L y) :
    Residual G D L := by
  by_contra hn
  obtain ⟨H,a,q,ih⟩ := minimalFailure (fun J => Residual J D L) hn
  apply q
  by_cases c : ∃ x y, H.Adj x y
  · obtain ⟨n,f,p,h,m⟩ := longest c
    apply restoreChain h p m (fun x => (deg_mono a x).trans (d x))
      (fun x => (deg_mono a x).trans (s x)) b
      (fun x y r u v => w x y (a r) (u.trans (deg_mono a x)) (v.trans (deg_mono a y)))
    apply ih
    exact lt_of_le_not_ge (fun _ _ r => r.1) fun j =>
      (j (h.adj 0 p)).2.1 ⟨0,Nat.zero_le _,rfl⟩
  push Not at c
  exact ⟨fun _ => D+1,fun _ _ => D,⟨fun _ => rfl,fun t => (c _ _ t).elim,
    fun t => (c _ _ t).elim,fun t => (c _ _ t).elim⟩,fun _ => .inl rfl,fun _ _ _ => .inl rfl⟩

end TotalColoringConjecture

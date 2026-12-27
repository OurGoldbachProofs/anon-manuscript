import TotalColoringConjecture.TccPathLists

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TotalColoringConjecture

def Step (n : ℕ) (B : Prop) (i j : ℕ) : Prop :=
  (i < n ∧ j = i+1) ∨ (B ∧ i = n ∧ j = 0)

def Allowed (D : ℕ) (L : ℕ → Finset ℕ) (i j c : ℕ) : Prop :=
  c = D ∨ c = D+1 ∨ (c ∈ L i ∧ c ∈ L j)

structure Strip (D n : ℕ) (B : Prop) (L : ℕ → Finset ℕ) (v f : ℕ → ℕ) : Prop where
  vertex : ∀ i ≤ n, v i = D+1 ∨ v i ∈ L i
  edge : ∀ i j, Step n B i j →
    Allowed D L i j (f i) ∧ v i ≠ v j ∧ v i ≠ f i ∧ v j ≠ f i ∧ f i ≠ f j

variable {D n : ℕ} {B : Prop} {L : ℕ → Finset ℕ}

def alt (D n i : ℕ) := D + (n-i+1)%2

theorem stripEven (p : n%2 = 1) (s : ∀ i ≤ n, 2 ≤ (L i).card)
    (b : ∀ i c, c ∈ L i → c < D) : ∃ v f, Strip D n B L v f := by
  obtain ⟨v,h,r⟩ := evenLists s p
  have a := fun i w => b i _ (h.1 i w)
  refine ⟨v,alt D n,fun i w => .inr (h.1 i w),?_⟩
  intro i j q
  rcases q with ⟨u,rfl⟩|⟨_,hi,rfl⟩
  · have := a i (by omega)
    have := a (i+1) (by omega)
    have := h.2 i u
    unfold Allowed alt
    omega
  subst i
  have := a 0 (by omega)
  have := a n le_rfl
  unfold Allowed alt
  omega

theorem stripEnd (p : 1 ≤ n) (u : B → n%2 = 0)
    (s : ∀ i, 0 < i → i < n → 2 ≤ (L i).card) (b : ∀ i c, c ∈ L i → c < D)
    (a r : ℕ) (ha : a ∈ L 0) (hr : r < D)
    (q : B → r ∈ L n ∧ r ∈ L 0 ∧ a ≠ r) : ∃ v f, Strip D n B L v f := by
  obtain ⟨g,h,w⟩ := pathLists (n := n-1) ha (fun i t z => s i t (by omega))
  let v := fun i => if i = n then D+1 else g i
  let f := fun i => if i = n then r else alt D n i
  have c (i : ℕ) (hi : i < n) : g i < D := b i _ (h.1 i (by omega))
  refine ⟨v,f,?_,?_⟩
  · intro i hi
    unfold v
    split
    · exact .inl rfl
    · exact .inr (h.1 _ (by omega))
  intro i j z
  rcases z with ⟨hi,rfl⟩|⟨hb,hi,rfl⟩
  · have := c i hi
    simp only [v,f,ite_eq_right hi.ne,Allowed,alt]
    split
    · omega
    · have := c (i+1) (by omega)
      have := h.2 i (by omega)
      omega
  subst i
  obtain ⟨r₁,r₂,r₃⟩ := q hb
  have := u hb
  have := b 0 a ha
  simp only [v,f,ite_eq_left rfl,ite_eq_right (show 0 ≠ n by omega),w,alt]
  exact ⟨.inr (.inr ⟨r₁,r₂⟩),by omega,by omega,r₃,by omega⟩

theorem makeStrip (p : 1 ≤ n) (s : ∀ i, 0 < i → i < n → 2 ≤ (L i).card)
    (b : ∀ i c, c ∈ L i → c < D) (l : 1 ≤ (L 0).card)
    (wrap : B → 2 ≤ (L 0).card ∧ 2 ≤ (L n).card ∧ ∃ r ∈ L n, r ∈ L 0) :
    ∃ v f, Strip D n B L v f := by
  by_cases t : B
  · obtain ⟨h,k,r,u,w⟩ := wrap t
    rcases Nat.mod_two_eq_zero_or_one n with z|z
    · obtain ⟨a,ha,d⟩ := other h r
      exact stripEnd p (fun _ => z) s b a r ha (b _ _ u) (fun _ => ⟨u,w,d.symm⟩)
    apply stripEven z _ b
    intro i hi
    by_cases g : i = n
    · rwa [g]
    by_cases f : i = 0
    · rwa [f]
    exact s i (by omega) (by omega)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp l
  exact stripEnd p (fun h => (t h).elim) s b a a ha (b _ _ ha) (fun h => (t h).elim)

noncomputable def link (n : ℕ) (B : Prop) (f : ℕ → ℕ) (i j : ℕ) : ℕ := by
  classical
  exact if Step n B i j then f i else f j

theorem stepLink (p : B → 2 ≤ n) {i j : ℕ} (h : Step n B i j) (f : ℕ → ℕ) :
    link n B f i j = f i ∧ link n B f j i = f i := by
  have q : ¬ Step n B j i := by
    intro r
    rcases h with h|h <;> rcases r with r|r
    · omega
    · have := p r.1; omega
    · have := p h.1; omega
    · have := p h.1; omega
  simp [link,h,q]

theorem linkProper (p : B → 2 ≤ n) {v f : ℕ → ℕ} (t : Strip D n B L v f)
    {i j : ℕ} (h : Step n B i j ∨ Step n B j i) :
    link n B f i j = link n B f j i ∧ v i ≠ v j ∧ v i ≠ link n B f i j ∧
    Allowed D L i j (link n B f i j) := by
  rcases h with h|h
  · rw [(stepLink p h f).1,(stepLink p h f).2]
    obtain ⟨a,b,c,_⟩ := t.edge _ _ h
    exact ⟨rfl,b,c,a⟩
  rw [(stepLink p h f).1,(stepLink p h f).2]
  obtain ⟨a,b,_,c,_⟩ := t.edge _ _ h
  exact ⟨rfl,b.symm,c,by unfold Allowed at *; tauto⟩

theorem linkInj (p : B → 2 ≤ n) {v f : ℕ → ℕ} (t : Strip D n B L v f)
    {i j k : ℕ} (h : Step n B i j ∨ Step n B j i)
    (q : Step n B i k ∨ Step n B k i) (a : link n B f i j = link n B f i k) : j = k := by
  rcases h with h|h <;> rcases q with q|q
  · unfold Step at *; omega
  · rw [(stepLink p h f).1,(stepLink p q f).2] at a
    exact ((t.edge _ _ q).2.2.2.2 a.symm).elim
  · rw [(stepLink p h f).2,(stepLink p q f).1] at a
    exact ((t.edge _ _ h).2.2.2.2 a).elim
  · unfold Step at *; omega

end TotalColoringConjecture

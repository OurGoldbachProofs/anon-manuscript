import TotalColoringConjecture.TccCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TotalColoringConjecture

def Line (L : ℕ → Finset ℕ) (n : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ i ≤ n, f i ∈ L i) ∧ ∀ i < n, f i ≠ f (i+1)

variable {L : ℕ → Finset ℕ} {n a b : ℕ} {f : ℕ → ℕ}

theorem Line.snoc (p : Line L n f) (h : a ∈ L (n+1)) (q : f n ≠ a) :
    ∃ g, Line L (n+1) g ∧ g 0 = f 0 ∧ g (n+1) = a := by
  let g := fun i => if i = n+1 then a else f i
  refine ⟨g,⟨?_,?_⟩,by simp [g],by simp [g]⟩
  · intro i hi
    by_cases r : i = n+1
    · simpa [r,g] using h
    · simpa [g,r] using p.1 i (by omega)
  intro i hi
  by_cases r : i = n
  · simpa [g,r] using q
  simpa [g,show i ≠ n+1 by omega,r] using p.2 i (by omega)

theorem other {s : Finset ℕ} (h : 2 ≤ s.card) (x : ℕ) : ∃ y ∈ s, x ≠ y := by
  obtain ⟨y,a,b⟩ := chooseOutside s {x} (by rw [Finset.card_singleton]; omega)
  exact ⟨y,a,fun q => b (Finset.mem_singleton.mpr q.symm)⟩

theorem pathLists (h : a ∈ L 0) (s : ∀ i, 0 < i → i ≤ n → 2 ≤ (L i).card) :
    ∃ f, Line L n f ∧ f 0 = a := by
  induction n with
  | zero => exact ⟨fun _ => a, ⟨by simpa,by simp⟩,rfl⟩
  | succ n ih =>
    obtain ⟨f,p,r⟩ := ih (fun i hi w => s i hi (by omega))
    obtain ⟨y,t,u⟩ := other (s (n+1) (by omega) le_rfl) (f n)
    obtain ⟨g,q,c,_⟩ := p.snoc t u
    exact ⟨g,q,c.trans r⟩

theorem forcedPrevious {x y : ℕ} (d : x ≠ y) (ha : a ∈ L 0) (hb : b ∈ L 0)
    (s : ∀ i ≤ n+1, 2 ≤ (L i).card)
    (u : ∀ f, Line L (n+1) f → f 0 = a → f (n+1) = x)
    (w : ∀ f, Line L (n+1) f → f 0 = b → f (n+1) = y) :
    (∀ f, Line L n f → f 0 = a → f n = y) ∧ (∀ f, Line L n f → f 0 = b → f n = x) := by
  obtain ⟨g,p,r⟩ := pathLists ha (fun i _ h => s i h)
  obtain ⟨t,q,k⟩ := pathLists hb (fun i _ h => s i h)
  have cx := p.1 (n+1) le_rfl
  have cy := q.1 (n+1) le_rfl
  rw [u g p r] at cx
  rw [w t q k] at cy
  constructor
  · intro f z e
    by_contra m
    obtain ⟨l,v,c,h⟩ := z.snoc cy m
    exact d ((u l v (c.trans e)).symm.trans h)
  intro f z e
  by_contra m
  obtain ⟨l,v,c,h⟩ := z.snoc cx m
  exact d (h.symm.trans (w l v (c.trans e)))

theorem forcedParity {x y : ℕ} (d : x ≠ y) (ha : a ∈ L 0) (hb : b ∈ L 0)
    (s : ∀ i ≤ n, 2 ≤ (L i).card)
    (u : ∀ f, Line L n f → f 0 = a → f n = x)
    (w : ∀ f, Line L n f → f 0 = b → f n = y) :
    (n%2 = 0 ∧ a = x ∧ b = y) ∨ (n%2 = 1 ∧ a = y ∧ b = x) := by
  induction n generalizing x y with
  | zero =>
    obtain ⟨f,p,r⟩ := pathLists ha (n := 0) (fun _ _ _ => by omega)
    obtain ⟨g,q,t⟩ := pathLists hb (n := 0) (fun _ _ _ => by omega)
    exact .inl ⟨rfl,r.symm.trans (u f p r),t.symm.trans (w g q t)⟩
  | succ n ih =>
    obtain ⟨u',w'⟩ := forcedPrevious d ha hb s u w
    have := ih d.symm (fun i h => s i (by omega)) u' w'
    omega

theorem evenLists (s : ∀ i ≤ n, 2 ≤ (L i).card) (p : n%2 = 1) :
    ∃ f, Line L n f ∧ f n ≠ f 0 := by
  by_contra! t
  obtain ⟨a,ha,_⟩ := other (s 0 (Nat.zero_le _)) 0
  obtain ⟨b,hb,d⟩ := other (s 0 (Nat.zero_le _)) a
  have := forcedParity d ha hb s (fun f h r => (t f h).trans r)
    (fun f h r => (t f h).trans r)
  omega

end TotalColoringConjecture

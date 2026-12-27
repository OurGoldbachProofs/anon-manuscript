module

public import CharTwoPadicLittlewoodNumberWalls.PlwFrameInner
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Finite.Lemmas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

/-! Four-neighbour connected components on the full two-sided wall. -/

namespace Plw

variable {K : Type*} [Field K] {d k : ℕ} {S : ℤ → K} {n : ℤ} {C : Set (ℕ × ℤ)}

def Adjacent (p q : ℕ × ℤ) : Prop :=
  (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) ∨
  (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1))

def ZeroStep (S : ℤ → K) (p q : ℕ × ℤ) : Prop :=
  Adjacent p q ∧ wall S q.1 q.2 = 0

/-- A component contains every adjacent zero and is connected through zero entries. -/
def ZeroComponent (S : ℤ → K) (C : Set (ℕ × ℤ)) : Prop :=
  C.Nonempty ∧ (∀ p ∈ C, wall S p.1 p.2 = 0) ∧
  (∀ p ∈ C, ∀ q, ZeroStep S p q → q ∈ C) ∧
  ∀ p ∈ C, ∀ q ∈ C, Relation.ReflTransGen (ZeroStep S) p q

def square (d : ℕ) (n : ℤ) (k : ℕ) : Set (ℕ × ℤ) :=
  {p | d < p.1 ∧ p.1 ≤ d+k ∧ n < p.2 ∧ p.2 ≤ n+k}

theorem zeroOfSquare (h : TopRun S d n k) {p : ℕ × ℤ} (hp : p ∈ square d n k) :
    wall S p.1 p.2 = 0 := by
  change d < p.1 ∧ p.1 ≤ d+k ∧ n < p.2 ∧ p.2 ≤ n+k at hp
  have e := topRun_square h (p.1-d-1) (p.2-n-1).toNat (by omega) (by omega)
  rw [show d+(p.1-d-1)+1 = p.1 by omega, show n + ↑(p.2-n-1).toNat + 1 = p.2 by omega] at e
  exact e

theorem frameNonzero (h : CappedRun S d n k) {a : ℕ} {b : ℤ}
    (ha : d ≤ a) (ha' : a ≤ d+k+1) (hb : n ≤ b) (hb' : b ≤ n+k+1)
    (hp : (a,b) ∉ square d n k) : wall S a b ≠ 0 := by
  simp only [square, Set.mem_ofPred_eq] at hp
  have e : a = d ∨ a = d+k+1 ∨ b = n ∨ b = n+k+1 := by omega
  rcases e with rfl | rfl | rfl | rfl
  · have g := (geomTop h.1 h.2.1 (b-n).toNat (by omega)).1
    unfold edgeA at g
    rwa [show n + ↑(b-n).toNat = b by omega] at g
  · have g := (geomBottom h (k+1-(b-n).toNat) (by omega)).1
    unfold edgeD at g
    rwa [show n + ↑(k+1-(k+1-(b-n).toNat)) = b by omega] at g
  · have g := (geomLeft h (a-d) (by omega)).1
    unfold edgeB at g
    rwa [show d+(a-d) = a by omega] at g
  · have g := (geomRight h (k+1-(a-d)) (by omega)).1
    unfold edgeC at g
    rwa [show d+(k+1-(k+1-(a-d))) = a by omega] at g

theorem squareClosed (h : CappedRun S d n k) {p q : ℕ × ℤ}
    (hp : p ∈ square d n k) (hs : ZeroStep S p q) : q ∈ square d n k := by
  obtain ⟨ha, hz⟩ := hs
  unfold Adjacent at ha
  change d < p.1 ∧ p.1 ≤ d+k ∧ n < p.2 ∧ p.2 ≤ n+k at hp
  by_contra hq
  exact frameNonzero h (by omega) (by omega) (by omega) (by omega) hq hz

theorem componentAtRun (h : CappedRun S d n k) (hc : ZeroComponent S C)
    (hs : (d+1,n+1) ∈ C) : C = square d n k := by
  apply Set.Subset.antisymm
  · intro p hp
    have path := hc.2.2.2 _ hs p hp
    clear hp
    induction path with
    | refl =>
      have := h.1
      simp only [square, Set.mem_ofPred_eq]
      omega
    | tail _ hstep ih => exact squareClosed h ih hstep
  · have row (i j : ℕ) (hi : i < k) (hj : j < k) : (d+i+1,n+j+1) ∈ C := by
      induction i with
      | zero =>
        induction j with
        | zero => simpa using hs
        | succ j ih =>
          exact hc.2.2.1 _ (ih (by omega)) _ ⟨Or.inl ⟨rfl, Or.inl (by dsimp; omega)⟩,
            topRun_square h.2.1 0 (j+1) hi hj⟩
      | succ i ih =>
        exact hc.2.2.1 _ (ih (by omega)) _ ⟨Or.inr ⟨rfl, Or.inl rfl⟩,
          topRun_square h.2.1 (i+1) j hi hj⟩
    rintro ⟨a,b⟩ hp
    simp only [square, Set.mem_ofPred_eq] at hp
    have e := row (a-d-1) (b-n-1).toNat (by omega) (by omega)
    rwa [show d+(a-d-1)+1 = a by omega, show n + ↑(b-n-1).toNat + 1 = b by omega] at e

/-- Pick the leftmost zero in the highest row, then stop at the first missing cell. -/
theorem componentRun (hc : ZeroComponent S C) (hf : C.Finite) :
    ∃ d n k, CappedRun S d n k ∧ (d+1,n+1) ∈ C := by
  classical
  obtain ⟨⟨r,y⟩, hy, hmin⟩ := Set.exists_min_image C Prod.fst hf hc.1
  cases r with
  | zero => simpa using hc.2.1 _ hy
  | succ d =>
    obtain ⟨⟨r,c⟩, ⟨hc', he⟩, hleft⟩ := Set.exists_min_image
      {p ∈ C | p.1 = d+1} Prod.snd (hf.sep _) ⟨_,hy,rfl⟩
    change r = d+1 at he
    subst r
    obtain ⟨q, _, hmax⟩ := Set.exists_max_image C Prod.snd hf hc.1
    have ex : ∃ i : ℕ, (d+1, c+i) ∉ C := by
      refine ⟨(q.2-c+1).toNat, fun hp => ?_⟩
      have := hmax _ hp
      dsimp at this
      omega
    let w := Nat.find ex
    have out : (d+1, c+w) ∉ C := Nat.find_spec ex
    have pos : 0 < w := by
      by_contra! hw
      have : w = 0 := by omega
      simp [this, hc'] at out
    have inside (i : ℕ) (hi : i < w) : (d+1,c+i) ∈ C :=
      not_not.mp (Nat.find_min ex hi)
    refine ⟨d, c-1, w, ⟨pos, ?_, ?_, ?_⟩, by simpa using hc'⟩
    · intro i hi
      rw [show c - 1 + (i : ℤ) + 1 = c + i by omega]
      refine ⟨hc.2.1 _ (inside i hi), fun hz => ?_⟩
      have := hmin _ (hc.2.2.1 _ (inside i hi) (d,c+i) ⟨Or.inr ⟨rfl, Or.inr rfl⟩,hz⟩)
      dsimp at this
      omega
    · intro hz
      have := hleft (d+1,c-1) ⟨hc.2.2.1 _ hc' _
        ⟨Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩,hz⟩,rfl⟩
      dsimp at this
      omega
    · rw [show c - 1 + (w : ℤ) + 1 = c + w by omega]
      exact fun hz => out (hc.2.2.1 _ (inside (w-1) (by omega)) _
        ⟨Or.inl ⟨rfl, Or.inl (by dsimp; omega)⟩,hz⟩)

theorem finiteComponentSquare (hc : ZeroComponent S C) (hf : C.Finite) :
    ∃ d n k, CappedRun S d n k ∧ C = square d n k := by
  obtain ⟨d,n,k,h,hs⟩ := componentRun hc hf
  exact ⟨d,n,k,h,componentAtRun h hc hs⟩

end Plw

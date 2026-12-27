import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

abbrev SmallColor := ℕ → ℕ → Bool

def smallSym (g : SmallColor) : Prop := ∀ x y, g x y = g y x

def smallClique (g : SmallColor) (b : Bool) (s : Finset ℕ) (k : ℕ) : Prop :=
  ∃ t ⊆ s, t.card = k ∧ ∀ x ∈ t, ∀ y ∈ t, x ≠ y → g x y = b

def smallGood (g : SmallColor) (s : Finset ℕ) (k l : ℕ) : Prop :=
  smallClique g true s k ∨ smallClique g false s l

def smallForces (n k l : ℕ) : Prop :=
  ∀ (g : SmallColor), smallSym g → ∀ (s : Finset ℕ), n ≤ s.card → smallGood g s k l

noncomputable def smallRamsey (k l : ℕ) : ℕ :=
  sInf {n | smallForces n k l}

def smallNbr (g : SmallColor) (b : Bool) (s : Finset ℕ) (v : ℕ) : Finset ℕ :=
  (s.erase v).filter (fun y => g v y = b)

theorem smallNbrSub (g : SmallColor) (b : Bool) (s : Finset ℕ) (v : ℕ) :
    smallNbr g b s v ⊆ s := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)

theorem smallNbrSum (g : SmallColor) {s : Finset ℕ} {v : ℕ} (hv : v ∈ s) :
    (smallNbr g true s v).card + (smallNbr g false s v).card + 1 = s.card := by
  have h := Finset.card_filter_add_card_filter_not (s := s.erase v) (fun y => g v y = true)
  simp only [Bool.not_eq_true] at h
  change _ + _ = _ at h
  unfold smallNbr
  rw [h]
  exact Finset.card_erase_add_one hv

variable {g : SmallColor} {k l a b : ℕ} {s t : Finset ℕ} {v : ℕ} {d : Bool}

theorem smallIncl (ht : t ⊆ s) (h : smallClique g d t k) : smallClique g d s k := by
  obtain ⟨u, hu, hc, he⟩ := h
  exact ⟨u, hu.trans ht, hc, he⟩

theorem smallExtend (hg : smallSym g) (hv : v ∈ s)
    (h : smallClique g d (smallNbr g d s v) k) : smallClique g d s (k + 1) := by
  obtain ⟨u, hu, hc, he⟩ := h
  have hn : v ∉ u := fun h' => (Finset.mem_erase.mp (Finset.mem_filter.mp (hu h')).1).1 rfl
  refine ⟨insert v u, Finset.insert_subset hv (hu.trans (smallNbrSub ..)), ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hn, hc]
  intro x hx y hy hxy
  rcases Finset.mem_insert.mp hx with rfl | hxu
  · rcases Finset.mem_insert.mp hy with rfl | hy
    · exact (hxy rfl).elim
    exact (Finset.mem_filter.mp (hu hy)).2
  rcases Finset.mem_insert.mp hy with rfl | hy
  · rw [hg]
    exact (Finset.mem_filter.mp (hu hxu)).2
  exact he _ hxu _ hy hxy

theorem smallRedCap (hg : smallSym g) (hv : v ∈ s) (bad : ¬smallGood g s (k + 1) l)
    (h : smallForces a k l) : (smallNbr g true s v).card < a := by
  by_contra! h'
  rcases h g hg _ h' with hr | hb
  · exact bad (.inl (smallExtend hg hv hr))
  exact bad (.inr (smallIncl (smallNbrSub ..) hb))

theorem smallBlueCap (hg : smallSym g) (hv : v ∈ s) (bad : ¬smallGood g s k (l + 1))
    (h : smallForces b k l) : (smallNbr g false s v).card < b := by
  by_contra! h'
  rcases h g hg _ h' with hr | hb
  · exact bad (.inl (smallIncl (smallNbrSub ..) hr))
  exact bad (.inr (smallExtend hg hv hb))

theorem smallSplit (ha : 0 < a) (h : smallForces a k (l + 1)) (j : smallForces b (k + 1) l) :
    smallForces (a + b) (k + 1) (l + 1) := by
  intro g hg s hs
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  by_contra bad
  have := smallNbrSum g hv
  have := smallRedCap hg hv bad h
  have := smallBlueCap hg hv bad j
  omega

theorem smallOne (s : Finset ℕ) (g : SmallColor) (b : Bool) (h : 1 ≤ s.card) :
    smallClique g b s 1 := by
  obtain ⟨v,hv⟩ := Finset.card_pos.mp h
  exact ⟨{v}, Finset.singleton_subset_iff.mpr hv, rfl, by simp⟩

theorem smallClassical (k l : ℕ) : smallForces ((k+l).choose k) (k+1) (l+1) := by
  induction k generalizing l with
  | zero =>
    intro g _ s hs
    exact .inl (smallOne s g true (by simpa using hs))
  | succ k ih =>
    induction l with
    | zero =>
      intro g _ s hs
      exact .inr (smallOne s g false (by simpa using hs))
    | succ l jl =>
      rw [Nat.succ_add, Nat.choose_succ_succ]
      apply smallSplit (Nat.choose_pos (by omega)) (ih _)
      rwa [Nat.succ_add k l, ← Nat.add_succ] at jl

theorem smallSwap (h : smallForces a k l) : smallForces a l k := by
  intro g hg s hs
  rcases h (fun i j => !(g i j)) (fun i j => by simp [hg i j]) s hs with r|b
  · right
    simpa [smallClique] using r
  left
  simpa [smallClique] using b

theorem smallUpperTwo (k : ℕ) : smallForces (k+1) (k+1) 2 := by
  simpa using smallClassical k 1

theorem smallBoundary (k : ℕ) (hk : 0 < k) : smallRamsey k 2 = k := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  apply le_antisymm (Nat.sInf_le (s := {n | smallForces n (m+1) 2}) (smallUpperTwo m))
  apply le_csInf (show {n | smallForces n (m+1) 2}.Nonempty from ⟨_,smallUpperTwo m⟩)
  intro n hn
  by_contra! h
  change smallForces n (m+1) 2 at hn
  rcases hn (fun _ _ => true) (fun _ _ => rfl) (Finset.range m) (by simp; omega) with hr|hb
  · obtain ⟨u,hu,hc,_⟩ := hr
    have := Finset.card_le_card hu
    rw [Finset.card_range] at this
    omega
  obtain ⟨u,_,hc,he⟩ := hb
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (show 1 < u.card by omega)
  exact Bool.noConfusion (he i hi j hj hij)

theorem smallUpperThree : smallForces 6 3 3 := smallClassical 2 2

def smallArc (g : SmallColor) (x y : ℕ) : ℕ :=
  if x < y ∧ g x y = true then 1 else 0

theorem smallDegree (hg : smallSym g) (s : Finset ℕ) (v : ℕ) :
    (smallNbr g true s v).card = ∑ y ∈ s, (smallArc g v y + smallArc g y v) := by
  have eq : smallNbr g true s v = s.filter (fun y => y ≠ v ∧ g v y = true) := by
    ext i
    simp [smallNbr, and_assoc, and_comm]
  rw [eq, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro y _
  unfold smallArc
  rw [hg y v]
  grind

theorem smallDegreeParity (hg : smallSym g) (s : Finset ℕ) :
    Even (∑ x ∈ s, (smallNbr g true s x).card) := by
  simp_rw [smallDegree hg, Finset.sum_add_distrib]
  exact ⟨_, congrArg (_ + ·) Finset.sum_comm⟩

theorem smallUpper34 : smallForces 9 3 4 := by
  intro g hg s hs
  by_contra bad
  have reg (v : ℕ) (hv : v ∈ s) :
      s.card = 9 ∧ (smallNbr g true s v).card = 3 := by
    have a := smallRedCap hg hv bad (smallSwap (smallUpperTwo 3))
    have b := smallBlueCap hg hv bad smallUpperThree
    have := smallNbrSum g hv
    omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  obtain ⟨t, ht⟩ := smallDegreeParity hg s
  rw [Finset.sum_congr rfl (fun x hx => (reg x hx).2), Finset.sum_const,
      (reg v hv).1, smul_eq_mul] at ht
  omega

theorem smallUpper35 : smallForces 14 3 5 :=
  smallSplit (by decide) (smallSwap (smallUpperTwo 4)) smallUpper34

theorem smallUpper44 : smallForces 18 4 4 :=
  smallSplit (by decide) smallUpper34 (smallSwap smallUpper34)

theorem smallRamseyOfWitness {n : ℕ} (hi : smallForces (n + 1) k l) (hg : smallSym g)
    (bad : ¬smallGood g (Finset.range n) k l) : smallRamsey k l = n + 1 := by
  apply le_antisymm (Nat.sInf_le (s := {m | smallForces m k l}) hi)
  apply le_csInf (show {m | smallForces m k l}.Nonempty from ⟨_,hi⟩)
  intro m hm
  by_contra! h
  change smallForces m k l at hm
  exact bad (hm g hg _ (by rw [Finset.card_range]; omega))

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.smallNbrSub
#print axioms DiagonalRamseyBookDescent.smallNbrSum
#print axioms DiagonalRamseyBookDescent.smallIncl
#print axioms DiagonalRamseyBookDescent.smallExtend
#print axioms DiagonalRamseyBookDescent.smallRedCap
#print axioms DiagonalRamseyBookDescent.smallBlueCap
#print axioms DiagonalRamseyBookDescent.smallSplit
#print axioms DiagonalRamseyBookDescent.smallOne
#print axioms DiagonalRamseyBookDescent.smallClassical
#print axioms DiagonalRamseyBookDescent.smallSwap
#print axioms DiagonalRamseyBookDescent.smallUpperTwo
#print axioms DiagonalRamseyBookDescent.smallBoundary
#print axioms DiagonalRamseyBookDescent.smallUpperThree
#print axioms DiagonalRamseyBookDescent.smallDegree
#print axioms DiagonalRamseyBookDescent.smallDegreeParity
#print axioms DiagonalRamseyBookDescent.smallUpper34
#print axioms DiagonalRamseyBookDescent.smallUpper35
#print axioms DiagonalRamseyBookDescent.smallUpper44
#print axioms DiagonalRamseyBookDescent.smallRamseyOfWitness

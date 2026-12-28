import GracefulTreeLabelingAndDecompositions.GtlIntervalMoves
import GracefulTreeLabelingAndDecompositions.GtlRelabel
import GracefulTreeLabelingAndDecompositions.GtlSymmetricStars
import GracefulTreeLabelingAndDecompositions.GtlAmalgamation
import GracefulTreeLabelingAndDecompositions.GtlLeafAlpha

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

def bananaBranch (n : ℕ) :=
  addLeaf (SimpleGraph.starGraph (0 : Fin (n+2))) (Fin.last (n+1))

theorem banana_branch_end (n : ℕ) :
    ∃ k f, IsAlpha (bananaBranch n) (n+2) k f ∧ f none = 0 := by
  have s := leaf_alpha (fin_star (n+1)).complemented (a := Fin.last (n+1)) (Nat.sub_self _)
  exact ⟨_,_,s.complemented,Nat.sub_self _⟩

def exceptionalBanana (m n r : ℕ) := wedge (bananaBranch r) (banana m n) none none

theorem banana_one_exception (m n r : ℕ) :
    Graceful (exceptionalBanana m n r) (r+2+(m+1)*(n+2)) := by
  obtain ⟨_,_,h,z⟩ := banana_branch_end r
  obtain ⟨_,g,t⟩ := uniform_banana m n
  exact amalgamate_zero h g z t

end GracefulTreeLabelingAndDecompositions

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} {G : SimpleGraph V} {m k : ℕ} {a : V}

def zag (m x : ℕ) := if 2*x ≤ m then 2*x else 2*(m-x)+1

theorem zag_zig {j : ℕ} (h : j ≤ m) : zag m (zig m j) = j := by
  unfold zag zig; split_ifs <;> omega

theorem zig_zag {x : ℕ} (h : x ≤ m) : zig m (zag m x) = x := by
  unfold zag zig; split_ifs <;> omega

def spokeLabels (n : ℕ) (a : V) (u v : ℕ → V) (i : ℕ) :=
  if i=0 then a else if i ≤ n then u (i-1) else v (i-n-1)

theorem first_row {i n : ℕ} (a : V) (u v : ℕ → V) (h : i<n) :
    spokeLabels n a u v (i+1) = u i := by simp [spokeLabels,show i+1 ≤ n by omega]

theorem second_row (i n : ℕ) (a : V) (u v : ℕ → V) :
    spokeLabels n a u v (n+1+i) = v i := by
  unfold spokeLabels
  split_ifs
  · omega
  · omega
  · congr 1; omega

structure ShortBranches [Fintype V] (G : SimpleGraph V) (a : V) (m k : ℕ) (u : ℕ → V)
    (L : ℕ → Finset V) : Prop where
  tree : G.IsTree
  order : Fintype.card V = m+1
  size : m = 2*k+1+mass L 0 (2*k+1)
  sorted : OrderedLoads L
  stem : ∀ i, i < 2*k+1 → G.Adj a (u i)
  leaves : ∀ i, i < 2*k+1 → ∀ x ∈ L i, G.Adj (u i) x
  span : ∀ x, x=a ∨ ∃ i, i < 2*k+1 ∧ (u i=x ∨ x ∈ L i)

structure BananaBranches [Fintype V] (G : SimpleGraph V) (a : V) (m k : ℕ) (u v : ℕ → V)
    (L : ℕ → Finset V) : Prop where
  tree : G.IsTree
  order : Fintype.card V = m+1
  size : m = 4*k+2+mass L 0 (2*k+1)
  sorted : OrderedLoads L
  stem : ∀ i, i < 2*k+1 → G.Adj a (u i) ∧ G.Adj (u i) (v i)
  leaves : ∀ i, i < 2*k+1 → ∀ x ∈ L i, G.Adj (v i) x
  span : ∀ x, x=a ∨ ∃ i, i < 2*k+1 ∧ (u i=x ∨ v i=x ∨ x ∈ L i)

theorem base_spokes {u : ℕ → V} {b : ℕ}
    (r : 2*k+1 ≤ m) (z : ℕ → V) (z0 : z 0 = a)
    (eq : ∀ i, i<2*k+1 → z (zig m (i+1)) = u i)
    (stem : ∀ i, i<2*k+1 → G.Adj a (u i)) (S : Finset ℕ) (p : 0 ∉ S)
    (w : ∀ i, i<2*k+1 → Off S m (zig m (i+1)))
    (h : 1 ≤ b) (l : b ≤ m) (d : b ≤ k ∨ m-k ≤ b) :
    ∃ x y, Off S m x ∧ Off S m y ∧ G.Adj (z x) (z y) ∧ gap x y=b := by
  have j : zag m b - 1 < 2*k+1 := by unfold zag; split <;> omega
  have c : zig m (zag m b - 1 + 1) = b := by
    rw [Nat.sub_add_cancel (show 1 ≤ zag m b by unfold zag; split <;> omega),zig_zag l]
  have e := eq _ j
  have q := w _ j
  rw [c] at e q
  exact ⟨0,b,⟨by omega,p⟩,q,by rw [z0,e];exact stem _ j,by unfold gap;omega⟩

end GracefulTreeLabelingAndDecompositions

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} [Fintype V] {G : SimpleGraph V} {m k : ℕ} {a : V}
variable {u v : ℕ → V} {L : ℕ → Finset V}

theorem short_branches_zero (b : ShortBranches G a m k u L) : RootZero G a m := by
  let S := Finset.Ico (k+1) (m-k)
  let z := fun x => spokeLabels (2*k+1) a u u (zag m x)
  let c := fun j => zig m (j+1)
  have size := b.size
  have z0 : z 0=a := by simp [z,zag,spokeLabels]
  have eq : ∀ i, i<2*k+1 → z (c i)=u i := by
    intro i e
    dsimp only [z,c]
    rw [zag_zig (by omega)]
    exact first_row _ _ _ e
  have bd : ∀ i, i<2*k+1 → Off S m (c i) := by
    intro i h
    simp only [Off,S,c,zig,Finset.mem_Ico]
    split <;> omega
  have p : 0 ∉ S := by simp [S]
  suffices ∃ f, IsGraceful G m f ∧ f (z 0)=0 ∧ ∀ x, Off S m x → f (z x)=x by
    obtain ⟨f,g,h,_⟩ := this
    exact ⟨f,g,by rwa [z0] at h⟩
  apply label_crown b.tree b.order L b.sorted c (fun i => m+i%2) (by intro i; omega)
    (2*k+1) _ z S _ _ _ p
  · intro j l
    exact ⟨bd j l,by rw [eq j l];exact b.leaves j l⟩
  · intro x
    rcases b.span x with rfl|⟨i,j,t|t⟩
    · exact .inl ⟨0,⟨by omega,p⟩,z0⟩
    · exact .inl ⟨_,bd i j,(eq i j).trans t⟩
    · exact .inr ⟨i,j,t⟩
  · intro d h l
    by_cases y : d ≤ k ∨ m-k ≤ d
    · exact Or.inr (base_spokes (by omega) z z0 eq b.stem S p bd h l y)
    exact .inl ⟨m-d,Finset.mem_Ico.mpr (by omega),by simp [gap,c,zig];omega⟩
  · intro j h
    simp only [c,zig]
    split_ifs <;> omega
  · dsimp [S];rw [Nat.card_Ico];omega
  · exact ⟨k+1,m-k,by omega,by omega,Or.inl rfl⟩
  · intro y h
    have := Finset.mem_Ico.mp h
    omega

theorem banana_branches_zero (b : BananaBranches G a m k u v L) : RootZero G a m := by
  let S := Finset.Ico (2*k+2) (m-2*k)
  let z := fun x => spokeLabels (2*k+1) a u v (zag m x)
  let c := fun j => zig m (2*k+1+1+j)
  have size := b.size
  have z0 : z 0=a := by simp [z,zag,spokeLabels]
  have e : ∀ i, i<2*k+1 → z (zig m (i+1))=u i := by
    intro i h
    dsimp only [z]
    rw [zag_zig (by omega)]
    exact first_row _ _ _ h
  have eq : ∀ i, i<2*k+1 → z (c i)=v i := by
    intro i h
    dsimp only [z,c]
    rw [zag_zig (by omega)]
    exact second_row _ _ _ _ _
  have a1 : ∀ i, i<2*k+1 → Off S m (zig m (i+1)) := by
    intro i h
    simp only [Off,S,zig,Finset.mem_Ico]
    split <;> omega
  have a2 : ∀ i, i<2*k+1 → Off S m (c i) := by
    intro i h
    simp only [Off,S,c,zig,Finset.mem_Ico]
    split <;> omega
  have p : 0 ∉ S := by simp [S]
  suffices ∃ f, IsGraceful G m f ∧ f (z 0)=0 ∧ ∀ x, Off S m x → f (z x)=x by
    obtain ⟨f,g,h,_⟩ := this
    exact ⟨f,g,by rwa [z0] at h⟩
  apply label_crown b.tree b.order L b.sorted c (fun i => m+1-i%2) (by intro i; omega)
    (2*k+1) _ z S _ _ _ p
  · intro j l
    exact ⟨a2 j l,by rw [eq j l];exact b.leaves j l⟩
  · intro x
    rcases b.span x with rfl|⟨i,j,t|t|t⟩
    · exact .inl ⟨0,⟨by omega,p⟩,z0⟩
    · exact .inl ⟨_,a1 i j,(e i j).trans t⟩
    · exact .inl ⟨_,a2 i j,(eq i j).trans t⟩
    · exact .inr ⟨i,j,t⟩
  · intro d h l
    by_cases y : d ≤ k ∨ m-k ≤ d
    · exact Or.inr (base_spokes (by omega) z z0 e (fun i h => (b.stem i h).1)
        S p a1 h l y)
    by_cases w : m-3*k-1 ≤ d
    · let i := m-k-1-d
      have j : i < 2*k+1 := by dsimp [i]; omega
      refine .inr ⟨_,_,a1 i j,a2 i j,?_,?_⟩
      · rw [e i j,eq i j];exact (b.stem i j).2
      · unfold gap c zig
        dsimp [i]
        split_ifs <;> omega
    refine .inl ⟨k+1+d,Finset.mem_Ico.mpr (by omega),?_⟩
    simp only [gap,c,zig]
    split <;> omega
  · intro j h
    simp only [c,zig]
    split_ifs <;> omega
  · dsimp [S];rw [Nat.card_Ico];omega
  · exact ⟨2*k+2,m-2*k,by omega,by omega,Or.inl rfl⟩
  · intro y h
    have := Finset.mem_Ico.mp h
    omega

end GracefulTreeLabelingAndDecompositions

namespace GracefulTreeLabelingAndDecompositions

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
variable {m k : ℕ} {a : V} {u v : ℕ → V} {L : ℕ → Finset V}

def shortBranch (r : ℕ) := SimpleGraph.starGraph (0 : Fin (r+2))

theorem short_branch_end (r : ℕ) :
    ∃ k f, IsAlpha (shortBranch r) (r+1) k f ∧ f (Fin.last (r+1))=0 :=
  ⟨_,_,(fin_star (r+1)).complemented,Nat.sub_self _⟩

-- An odd core has an arbitrary list of stars arranged by parity.
-- For even degree choose any one star as the extra branch.
inductive IsBanana : {W : Type} → SimpleGraph W → ℕ → Prop where
  | odd {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {m k : ℕ}
      {a : V} {u : ℕ → V} {L : ℕ → Finset V} {v : ℕ → V} [Fintype V]
      (b : BananaBranches G a m k u v L) (e : H ≃g G) : IsBanana H m
  | even {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {m k : ℕ}
      {a : V} {u : ℕ → V} {L : ℕ → Finset V} {v : ℕ → V} [Fintype V] [DecidableEq V]
      (r : ℕ) (b : BananaBranches G a m k u v L)
      (e : H ≃g wedge (bananaBranch r) G none a) : IsBanana H (r+2+m)

theorem all_bananas (s : IsBanana H m) : Graceful H m := by
  cases s with
  | odd b e =>
    obtain ⟨_,p,_⟩ := banana_branches_zero b
    exact ⟨_,pull_graceful e p⟩
  | even r b e =>
    obtain ⟨_,_,q,x⟩ := banana_branch_end r
    obtain ⟨_,p,y⟩ := banana_branches_zero b
    obtain ⟨_,z⟩ := amalgamate_zero q p x y
    exact ⟨_,pull_graceful e z⟩

inductive RadiusTwo : {W : Type} → SimpleGraph W → ℕ → Prop where
  | point {W : Type} {H : SimpleGraph W} (e : H ≃g SimpleGraph.pathGraph 1) : RadiusTwo H 0
  | odd {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {m k : ℕ}
      {a : V} {u : ℕ → V} {L : ℕ → Finset V} [Fintype V] (b : ShortBranches G a m k u L) (e : H ≃g G) : RadiusTwo H m
  | even {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {m k : ℕ}
      {a : V} {u : ℕ → V} {L : ℕ → Finset V} [Fintype V] [DecidableEq V] (r : ℕ) (b : ShortBranches G a m k u L)
      (e : H ≃g wedge (shortBranch r) G (Fin.last (r+1)) a) : RadiusTwo H (r+1+m)

theorem radius_two_graceful (s : RadiusTwo H m) : Graceful H m := by
  cases s with
  | point e => exact ⟨_,pull_graceful e (path_alpha 0).toIsGraceful⟩
  | odd b e =>
    obtain ⟨_,p,_⟩ := short_branches_zero b
    exact ⟨_,pull_graceful e p⟩
  | even r b e =>
    obtain ⟨_,_,q,x⟩ := short_branch_end r
    obtain ⟨_,p,y⟩ := short_branches_zero b
    obtain ⟨_,z⟩ := amalgamate_zero q p x y
    exact ⟨_,pull_graceful e z⟩

end GracefulTreeLabelingAndDecompositions

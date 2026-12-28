import ErdosHajnalBlockadesAndSixVertexSystems.EhbBGyarfasStep
import Mathlib.Combinatorics.SimpleGraph.Hasse

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V : Type}

/-- Prepend an endpoint with precisely one prescribed neighbor on an induced path. -/
theorem prepend_path {G : SimpleGraph V} {x : V} {k : ℕ}
    (f : SimpleGraph.Embedding (SimpleGraph.pathGraph (k+1)) G)
    (he : G.Adj x (f 0)) (hn : ∀ i, i ≠ 0 → Gᶜ.Adj x (f i)) :
    ∃ g : SimpleGraph.Embedding (SimpleGraph.pathGraph (k+2)) G,
      g 0 = x ∧ ∀ i, g i.succ = f i := by
  let e : Fin (k+2) → V := Fin.cons x f
  have fresh : ∀ i, x ≠ f i := by
    intro i
    by_cases hi : i = 0
    · exact hi.symm ▸ he.ne
    · exact (hn i hi).ne
  have spot : ∀ i, G.Adj x (f i) ↔ i = 0 := by
    intro i
    refine ⟨?_,fun h => h.symm ▸ he⟩
    intro h
    by_contra hi
    exact ((SimpleGraph.compl_adj _ _ _).mp (hn i hi)).2 h
  have inj : Function.Injective e := by
    intro i j
    induction i using Fin.cases <;> induction j using Fin.cases
    · exact fun _ => rfl
    · intro h
      exact (fresh _ h).elim
    · intro h
      exact (fresh _ h.symm).elim
    · intro h
      exact congrArg Fin.succ (f.injective h)
  have rel : ∀ i j, G.Adj (e i) (e j) ↔ (SimpleGraph.pathGraph (k+2)).Adj i j := by
    intro i j
    induction i using Fin.cases <;> induction j using Fin.cases
    · simp
    · rename_i j
      change G.Adj x (f j) ↔ _
      rw [spot, SimpleGraph.pathGraph_adj]
      simp only [Fin.val_zero,Fin.val_succ,Fin.ext_iff]
      omega
    · rename_i i
      change G.Adj (f i) x ↔ _
      rw [SimpleGraph.adj_comm, spot, SimpleGraph.pathGraph_adj]
      simp only [Fin.val_zero,Fin.val_succ,Fin.ext_iff]
      omega
    · rename_i i j
      change G.Adj (f i) (f j) ↔ _
      rw [f.map_rel_iff, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj]
      simp only [Fin.val_succ]
      omega
  exact ⟨⟨⟨e,inj⟩,fun {_ _} => rel _ _⟩,rfl,fun _ => rfl⟩

/-- A rooted path inside a cohesive host, retaining a distinct reservoir
for each recursive call. -/
theorem gyarfas_rooted {G : SimpleGraph V} {S A : Finset V} {x : V} {t d : ℕ}
    (coh : Cohesive G S t) (ht : 0 < t)
    (deg : ∀ y ∈ S, (rowIn G y S).card < d)
    (ha : A ⊆ S) (con : CutConnected G A) (hxs : x ∈ S)
    (hx : Touches G x A) (k : ℕ) (hc : 3*t + k*(d+t) ≤ A.card) :
    ∃ f : SimpleGraph.Embedding (SimpleGraph.pathGraph (k+1)) G,
      f 0 = x ∧ ∀ i, i ≠ 0 → f i ∈ A := by
  induction k generalizing x A with
  | zero =>
    have inj : Function.Injective (fun _ : Fin 1 => x) :=
      fun _ _ _ => Subsingleton.elim _ _
    refine ⟨⟨⟨_,inj⟩,?_⟩,rfl,fun i hi => (hi (Subsingleton.elim (α := Fin 1) i 0)).elim⟩
    intro i j
    rw [Subsingleton.elim (α := Fin 1) i j]
    simp
  | succ k ih =>
    rw [Nat.succ_mul k] at hc
    have hd := (Finset.card_le_card (rowIn_mono G x ha)).trans_lt (deg _ hxs)
    obtain ⟨T,hT,ct,c,far,y,hy,e,w⟩ :=
      gyarfas_step (cohesive_mono coh ha) ht con hx hd (by omega)
    obtain ⟨f,hf,tail⟩ := ih (hT.trans ha) c (ha hy) w (by omega)
    obtain ⟨g,hg,step⟩ := prepend_path f (by rwa [hf]) (fun _ hi => far _ (tail _ hi))
    refine ⟨g,hg,?_⟩
    intro i hi
    induction i using Fin.cases with
    | zero => exact (hi rfl).elim
    | succ j =>
      rw [step]
      by_cases e' : j = 0
      · rwa [e',hf]
      · exact hT (tail _ e')

theorem gyarfas_path {G : SimpleGraph V} {S : Finset V} {k t d : ℕ}
    (coh : Cohesive G S t) (ht : 0 < t)
    (deg : ∀ y ∈ S, (rowIn G y S).card < d)
    (hs : 4*t + k*(d+t) ≤ S.card) :
    Nonempty (SimpleGraph.Embedding (SimpleGraph.pathGraph (k+1)) G) := by
  classical
  obtain ⟨T,hT,ct,_,c⟩ := cohesive_giant coh ht (by omega)
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  obtain ⟨f,_⟩ := gyarfas_rooted coh ht deg hT c (hT hx) ⟨x,hx,Or.inl rfl⟩ k (by omega)
  exact ⟨f⟩

/-- A linear anticomplete pair in a sparse path-free graph. -/
theorem gyarfas_pair {G : SimpleGraph V} {S : Finset V} {k t d : ℕ}
    (hf : InducedFree (SimpleGraph.pathGraph (k+1)) G) (ht : 0 < t)
    (deg : ∀ y ∈ S, (rowIn G y S).card < d)
    (hs : 4*t + k*(d+t) ≤ S.card) :
    ∃ A ⊆ S, ∃ B ⊆ S, t ≤ A.card ∧ t ≤ B.card ∧ FullCross Gᶜ A B := by
  by_contra h
  exact hf (gyarfas_path (fun A ha B hb a b e => h ⟨A,ha,B,hb,a,b,e⟩) ht deg hs)

end Ehb

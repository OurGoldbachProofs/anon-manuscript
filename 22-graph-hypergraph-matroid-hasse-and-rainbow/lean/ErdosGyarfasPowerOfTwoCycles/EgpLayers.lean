import Mathlib
import ErdosGyarfasPowerOfTwoCycles.EgpCycles

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ErdosGyarfasPowerOfTwoCycles

variable {A V : Type*} [AddCommGroup A] {G : SimpleGraph V}

theorem twoLayers (X Y : A → V) (ix : Function.Injective X)
    (iy : Function.Injective Y) (dis : ∀ x y, X x ≠ Y y) (a b : A)
    (ha : a ≠ 0) (hb : b ≠ 0) (outer : ∀ t, G.Adj (X t) (X (t+a)))
    (inner : ∀ t, G.Adj (Y t) (Y (t+b))) (spoke : ∀ t, G.Adj (X t) (Y t)) :
    HasCycle G 4 ∨ HasCycle G 8 := by
  have u : G.Adj (X 0) (X a) := by simpa using outer 0
  have w : G.Adj (Y 0) (Y b) := by simpa using inner 0
  by_cases eq : a = b ∨ a+b = 0
  · have e : G.Adj (Y a) (Y 0) := by
      rcases eq with rfl | h
      · exact w.symm
      · simpa [h] using inner a
    exact Or.inl (square u (spoke a) e (spoke 0).symm (dis _ _) (dis _ _))
  right
  push Not at eq
  have p : G.Adj (X (a+b)) (X b) := by simpa [add_comm] using (outer b).symm
  have yx (x y : A) : Y x ≠ X y := (dis y x).symm
  apply cycleFromList (X 0) [X a,Y a,Y (a+b),X (a+b),X b,Y b,Y 0] rfl (by simp)
  · simp [ix.eq_iff, iy.eq_iff, dis,yx, ha, hb, ha.symm, hb.symm, eq.1, eq.2, eq.2.symm]
  · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
    exact ⟨u,spoke a,inner a,(spoke _).symm,p,spoke b,w.symm,(spoke _).symm,by simp⟩

def generalizedPetersen (n k : ℕ) : SimpleGraph (Bool × ZMod n) :=
  SimpleGraph.fromRel fun x y =>
    (x.1 ≠ y.1 ∧ x.2 = y.2) ∨
    (x.1 = y.1 ∧ y.2 = x.2 + (if x.1 then (k : ZMod n) else 1))

theorem petersenAll {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) (lt : k < n) :
    HasCycle (generalizedPetersen n k) 4 ∨ HasCycle (generalizedPetersen n k) 8 := by
  let : NeZero n := ⟨by omega⟩
  have nonzero (i : ℕ) (hi : 1 ≤ i) (hl : i < n) : (i : ZMod n) ≠ 0 := by
    intro h
    have a := ZMod.val_natCast_of_lt hl
    rw [h,ZMod.val_zero] at a
    omega
  have one : (1 : ZMod n) ≠ 0 := by simpa using nonzero 1 le_rfl (by omega)
  have kne := nonzero k hk lt
  refine twoLayers (fun t => (false,t)) (fun t => (true,t))
    (by intro x y h; exact congrArg Prod.snd h)
    (by intro x y h; exact congrArg Prod.snd h)
    (by simp) 1 (k : ZMod n) one kne ?_ ?_ ?_
  · intro t
    exact (SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨by simp [one],Or.inl (Or.inr ⟨rfl,rfl⟩)⟩
  · intro t
    exact (SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨by simp [kne],Or.inl (Or.inr ⟨rfl,rfl⟩)⟩
  · intro t
    exact (SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨by simp,Or.inl (Or.inl ⟨by simp,rfl⟩)⟩

variable {W : Type*} {H : SimpleGraph W}

theorem boxSquare {a b : V} {x y : W} (ab : G.Adj a b) (xy : H.Adj x y) :
    HasCycle (G.boxProd H) 4 :=
  square (a := (a,x)) (b := (b,x)) (c := (b,y)) (d := (a,y))
    (SimpleGraph.boxProd_adj_left.mpr ab) (SimpleGraph.boxProd_adj_right.mpr xy)
    (SimpleGraph.boxProd_adj_left.mpr ab.symm) (SimpleGraph.boxProd_adj_right.mpr xy.symm)
    (by simp [ab.ne]) (by simp [ab.ne.symm])

def tensorGraph (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj u v := G.Adj u.1 v.1 ∧ H.Adj u.2 v.2
  symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.symm⟩⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

def strongGraph (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) :=
  G.boxProd H ⊔ tensorGraph G H

def lexGraph (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj u v := G.Adj u.1 v.1 ∨ (u.1 = v.1 ∧ H.Adj u.2 v.2)
  symm := ⟨fun _ _ e => e.imp SimpleGraph.Adj.symm (fun h => ⟨h.1.symm,h.2.symm⟩)⟩
  loopless := ⟨fun _ e => e.elim (·.ne rfl) (fun h => h.2.ne rfl)⟩

theorem strongSquare {a b : V} {x y : W} (ab : G.Adj a b) (xy : H.Adj x y) :
    HasCycle (strongGraph G H) 4 := cycleMono le_sup_left (boxSquare ab xy)

theorem tensorSquare {a b c : V} {x y z : W} (ab : G.Adj a b) (bc : G.Adj b c)
    (xy : H.Adj x y) (yz : H.Adj y z) (ac : a ≠ c) (xz : x ≠ z) :
    HasCycle (tensorGraph G H) 4 :=
  square (G := tensorGraph G H) (a := (a,y)) (b := (b,x)) (c := (c,y)) (d := (b,z))
    ⟨ab,xy.symm⟩ ⟨bc,xy⟩ ⟨bc.symm,yz⟩ ⟨ab.symm,yz.symm⟩ (by simp [ac]) (by simp [xz])

theorem lexSquare {a b : V} {x y : W} (ab : G.Adj a b) (xy : x ≠ y) (H : SimpleGraph W) :
    HasCycle (lexGraph G H) 4 :=
  square (G := lexGraph G H) (a := (a,x)) (b := (b,x)) (c := (a,y)) (d := (b,y))
    (Or.inl ab) (Or.inl ab.symm) (Or.inl ab) (Or.inl ab.symm) (by simp [xy]) (by simp [xy])

end ErdosGyarfasPowerOfTwoCycles

#print axioms ErdosGyarfasPowerOfTwoCycles.twoLayers
#print axioms ErdosGyarfasPowerOfTwoCycles.petersenAll
#print axioms ErdosGyarfasPowerOfTwoCycles.boxSquare
#print axioms ErdosGyarfasPowerOfTwoCycles.strongSquare
#print axioms ErdosGyarfasPowerOfTwoCycles.tensorSquare
#print axioms ErdosGyarfasPowerOfTwoCycles.lexSquare

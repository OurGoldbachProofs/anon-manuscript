import TutteFlowBoundaryPotentialSystems.TfbMinority

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb

namespace Kochol

variable {V E : Type}

def rotor : Equiv.Perm (Fin 5) := Equiv.addRight 1

/-- The five terminal edges point from their recorded endpoints into the root. -/
def rooted (G : Network V E) (t : Fin 5 → V) : Network (Option V) (E ⊕ Fin 5) where
  src := Sum.elim (fun e => some (G.src e)) (fun i => some (t i))
  tgt := Sum.elim (fun e => some (G.tgt e)) (fun _ => none)

/-- The hub stays a vertex. Only the five rim vertices are replaced by copies. -/
def crown (G : Network V E) (t : Fin 5 → V) :
    Network (Option (Fin 5 × V)) ((Fin 5 × E) ⊕ (Fin 5 × Fin 3)) where
  src := Sum.elim (fun e => some (e.1, G.src e.2))
    (fun e => some (e.1, ![t 0,t 1,t 2] e.2))
  tgt := Sum.elim (fun e => some (e.1, G.tgt e.2))
    (fun e => ![none,some (rotor e.1,t 3),some (rotor e.1,t 4)] e.2)

def rotorCost (z : Bool) (s : Fin 5 → Bool) (i : Fin 5) : ℕ :=
  changeCost (s i) z + (changeCost (s i) (s (rotor i)) + changeCost (s i) (s (rotor i)))

theorem rotor_bound (z : Bool) (s : Fin 5 → Bool) (h : ∃ i, s i ≠ z) :
    5 ≤ ∑ i, rotorCost z s i := by
  have test : ∀ b : Bool, allBits 5
      (fun r => decide ((∃ j, r j ≠ b) → 5 ≤ ∑ j, rotorCost b r j)) = true := by
    decide +kernel
  exact of_decide_eq_true (allBits_sound _ _ (test z) s) h

theorem change_triangle : ∀ a b c d : Bool, changeCost a b ≤
    changeCost c d + changeCost c a + changeCost d b := by decide

variable [Fintype E]

theorem rooted_cut (G : Network V E) (t : Fin 5 → V) (s : Option V → Bool) :
    cut (rooted G t) s =
      cut G (fun v => s (some v)) + ∑ i, changeCost (s (some (t i))) (s none) := by
  rw [cut, Fintype.sum_sum_type]
  rfl

noncomputable def rowBit (s : V → Bool) (z : Bool) : Bool := by
  classical
  exact if ∃ v, s v ≠ z then !z else z

theorem flatten (G : Network V E) (t : Fin 5 → V) (s : V → Bool) (z : Bool)
    (strong : EdgeConnected (rooted G t) 5) :
    ∑ j, changeCost (s (t j)) (rowBit s z) ≤ cut G s := by
  by_cases h : ∃ v, s v ≠ z
  · obtain ⟨u,hu⟩ := h
    by_cases h' : ∃ v, s v = z
    · obtain ⟨v,hv⟩ := h'
      let p : Option V → Bool := fun a => a.elim z s
      have h5 : 5 ≤ cut (rooted G t) p := by
        cases z
        · exact strong p ⟨some u,Bool.eq_true_of_not_eq_false hu⟩ ⟨some v,hv⟩
        · exact strong p ⟨some v,hv⟩ ⟨some u,Bool.eq_false_of_not_eq_true hu⟩
      rw [rooted_cut] at h5
      change 5 ≤ cut G s + ∑ j, changeCost (s (t j)) z at h5
      have eq : (∑ j, changeCost (s (t j)) z) + (∑ j, changeCost (s (t j)) (!z)) = 5 := by
        rw [← Finset.sum_add_distrib]
        have flip : ∀ b c : Bool, changeCost b c + changeCost b (!c) = 1 := by decide
        simp [flip]
      have e : rowBit s z = !z := by simp [rowBit, show ∃ v, s v ≠ z from ⟨u,hu⟩]
      rw [e]
      omega
    · push Not at h'
      have he : ∀ v, s v = !z := by
        intro v
        specialize h' v
        cases z <;> cases hp : s v <;> simp_all
      have e : rowBit s z = !z := by simp [rowBit, show ∃ v, s v ≠ z from ⟨u,hu⟩]
      simp [he,e,changeCost]
  · have e : rowBit s z = z := by simp [rowBit,h]
    push Not at h
    simp [e,h,changeCost]

def links (z : Bool) (p : Fin 5 → Fin 5 → Bool) (i : Fin 5) : ℕ :=
  changeCost (p i 0) z + (changeCost (p i 1) (p (rotor i) 3) +
    changeCost (p i 2) (p (rotor i) 4))

theorem crown_cut (G : Network V E) (t : Fin 5 → V) (s : Option (Fin 5 × V) → Bool) :
    cut (crown G t) s = (∑ i, cut G (fun v => s (some (i,v)))) +
      ∑ i, links (s none) (fun j k => s (some (j,t k))) i := by
  rw [cut, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  congr 1

theorem compare_links (z : Bool) (p : Fin 5 → Fin 5 → Bool) (r : Fin 5 → Bool) :
    ∑ i, rotorCost z r i ≤ (∑ i, ∑ j, changeCost (p i j) (r i)) + ∑ i, links z p i := by
  let left := fun i => changeCost (p i 0) (r i) +
    (changeCost (p i 1) (r i) + changeCost (p i 2) (r i))
  let right := fun i => changeCost (p i 3) (r i) + changeCost (p i 4) (r i)
  have eq : (∑ i, ∑ j, changeCost (p i j) (r i)) = ∑ i, (left i + right (rotor i)) := by
    rw [Finset.sum_add_distrib, Equiv.sum_comp rotor right, ← Finset.sum_add_distrib]
    apply Fintype.sum_congr
    intro i
    simp [left,right,Fin.sum_univ_succ,add_assoc]
  rw [eq, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h0 := change_triangle (r i) z (p i 0) z
  have h1 := change_triangle (r i) (r (rotor i)) (p i 1) (p (rotor i) 3)
  have h2 := change_triangle (r i) (r (rotor i)) (p i 2) (p (rotor i) 4)
  rw [show changeCost z z = 0 by simp [changeCost]] at h0
  unfold left right rotorCost links
  omega

theorem crown_five (G : Network V E) (t : Fin 5 → V) (strong : EdgeConnected (rooted G t) 5) :
    EdgeConnected (crown G t) 5 := by
  rintro s ⟨u,hu⟩ ⟨v,hv⟩
  let z := s none
  let q := fun i w => s (some (i,w))
  let r := fun i => rowBit (q i) z
  have hit : ∃ i, r i ≠ z := by
    have mixed : ∃ x, s x ≠ z := by
      by_contra! h
      rw [h] at hu hv
      simp [hu] at hv
    obtain ⟨x,hx⟩ := mixed
    match x with
    | none => exact (hx rfl).elim
    | some (i,w) =>
      have h : ∃ a, q i a ≠ z := ⟨w,hx⟩
      exact ⟨i, by simp [r,rowBit,h]⟩
  rw [crown_cut]
  refine le_trans (rotor_bound z r hit) ?_
  refine le_trans (compare_links z (fun i j => q i (t j)) r) ?_
  exact Nat.add_le_add_right (Finset.sum_le_sum (fun i _ => flatten G t (q i) z strong)) _

variable [DecidableEq V]

def ports (f : (Fin 5 × E) ⊕ (Fin 5 × Fin 3) → ZMod 3) (i : Fin 5) : Fin 5 → ZMod 3 :=
  ![f (.inr (i,0)),f (.inr (i,1)),f (.inr (i,2)),
    -f (.inr (rotor.symm i,1)),-f (.inr (rotor.symm i,2))]

def Extends (G : Network V E) (t : Fin 5 → V) (p : Fin 5 → ZMod 3) : Prop :=
  ∃ g : E → ZMod 3, (∀ e, g e ≠ 0) ∧ ∀ v,
    boundary G g v + ∑ j, point (t j) (p j) v = 0

theorem crown_boundary (G : Network V E) (t : Fin 5 → V)
    (f : (Fin 5 × E) ⊕ (Fin 5 × Fin 3) → ZMod 3) (i : Fin 5) (v : V) :
    boundary (crown G t) f (some (i,v)) =
      boundary G (fun e => f (.inl (i,e))) v + ∑ j, point (t j) (ports f i j) v := by
  rw [boundary_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  congr 1
  · rw [Finset.sum_comm]
    rw [boundary_apply]
    apply Finset.sum_congr rfl
    intro e _
    simp only [crown,Sum.elim_inl,Option.some.injEq,Prod.mk.injEq,ite_and,Finset.sum_sub_distrib]
    simp
  · have three (g : Fin 3 → ZMod 3) : ∑ j, g j = g 0 + (g 1 + g 2) := by
      simp [Fin.sum_univ_succ]
    simp only [three]
    refine Eq.trans (b := (∑ k, ((if k = i ∧ t 0 = v then f (.inr (k,0)) else 0) - 0 +
      (((if k = i ∧ t 1 = v then f (.inr (k,1)) else 0) -
        (if rotor k = i ∧ t 3 = v then f (.inr (k,1)) else 0)) +
       ((if k = i ∧ t 2 = v then f (.inr (k,2)) else 0) -
        (if rotor k = i ∧ t 4 = v then f (.inr (k,2)) else 0)))))) ?_ ?_
    · apply Finset.sum_congr rfl
      intro k _
      simp [crown]
    simp only [← Equiv.eq_symm_apply, ite_and, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have neg (x : V) (a : ZMod 3) :
        (if x = v then -a else 0) = -(if x = v then a else 0) := by split <;> simp
    simp [ports,point,Fin.sum_univ_succ,neg]
    abel

theorem rotor_agreement (p : Fin 5 → Bool) : ∃ i, p i = p (rotor.symm i) := by
  have test : allBits 5 (fun q => decide (∃ j, q j = q (rotor.symm j))) = true := by
    decide +kernel
  exact of_decide_eq_true (allBits_sound _ _ test p)

set_option synthInstance.maxSize 4096 in
theorem terminal_pattern : ∀ a b c d e : ZMod 3,
    a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → e ≠ 0 →
    a + (b + (c + (-d + -e))) = 0 → ((b = c) ↔ (d = e)) →
    b = -a ∧ c = -a ∧ d = a ∧ e = a := by decide +kernel

theorem opposite_ternary : ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 → a = b ∨ a = -b := by decide

theorem extends_neg (G : Network V E) (t : Fin 5 → V) (p : Fin 5 → ZMod 3)
    (h : Extends G t p) : Extends G t (-p) := by
  obtain ⟨g,hg,eq⟩ := h
  refine ⟨-g, fun e => neg_ne_zero.mpr (hg e), fun v => ?_⟩
  have z : boundary G (-g) v = -boundary G g v := by
    have hz := boundary_add G g (-g)
    rw [add_neg_cancel, show boundary G (0 : E → ZMod 3) = 0 by
      ext u; simp [boundary_apply]] at hz
    exact congrFun (eq_neg_of_add_eq_zero_right hz.symm) v
  have rev (j : Fin 5) : point (t j) ((-p) j) v = -point (t j) (p j) v := by
    simp only [point,Pi.neg_apply]
    split <;> simp
  simp only [z,rev,Finset.sum_neg_distrib,← neg_add,eq,neg_zero]

variable [Fintype V]

theorem balance_ports (G : Network V E) (t : Fin 5 → V) (p : Fin 5 → ZMod 3)
    (ext : Extends G t p) : ∑ j, p j = 0 := by
  obtain ⟨g,_,eq⟩ := ext
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => eq v)
  rw [Finset.sum_add_distrib, boundary_total, zero_add, Finset.sum_comm] at h
  simpa [point] using h

def FiveFlow : Prop := ∀ (W F : Type) [Fintype W] [DecidableEq W] [Fintype F]
    (H : Network W F), EdgeConnected H 5 → HasFlow H (ZMod 3)

theorem specified_spoke (five : FiveFlow) (G : Network V E) (t : Fin 5 → V)
    (strong : EdgeConnected (rooted G t) 5) (x : ZMod 3) (hx : x ≠ 0) :
    Extends G t ![x,-x,-x,-x,-x] := by
  obtain ⟨f,nf,hf⟩ := five _ _ _ (crown_five G t strong)
  obtain ⟨i,hi⟩ := rotor_agreement (fun k => decide (f (.inr (k,1)) = f (.inr (k,2))))
  have ext : Extends G t (ports f i) := by
    refine ⟨fun e => f (.inl (i,e)),fun e => nf _,fun v => ?_⟩
    rw [← crown_boundary, hf]
    rfl
  have eq := balance_ports G t _ ext
  simp [ports,Fin.sum_univ_succ] at eq
  simp only [decide_eq_decide] at hi
  obtain ⟨b,c,d,e⟩ := terminal_pattern _ _ _ _ _ (nf (.inr (i,0))) (nf (.inr (i,1)))
    (nf (.inr (i,2))) (nf (.inr (rotor.symm i,1))) (nf (.inr (rotor.symm i,2))) eq hi
  rcases opposite_ternary _ _ (nf (.inr (i,0))) hx with h | h
  · rw [show ![x,-x,-x,-x,-x] = ports f i by
      funext j; fin_cases j <;> simp [ports,b,c,d,e,h]]
    exact ext
  · rw [show ![x,-x,-x,-x,-x] = -ports f i by
      funext j; fin_cases j <;> simp [ports,b,c,d,e,h]]
    exact extends_neg G t _ ext

theorem minority_index (p : Fin 5 → ZMod 3) (nz : ∀ j, p j ≠ 0) (bal : ∑ j, p j = 0) :
    ∃ j, ∀ k, k ≠ j → p k = -p j := by
  have test : ∀ a b c d e : ZMod 3, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → e ≠ 0 →
      a + (b + (c + (d + e))) = 0 →
      ∃ j : Fin 5, ∀ k, k ≠ j → ![a,b,c,d,e] k = - ![a,b,c,d,e] j := by
    decide +kernel
  simp [Fin.sum_univ_succ] at bal
  have he := test _ _ _ _ _ (nz 0) (nz 1) (nz 2) (nz 3) (nz 4) bal
  rw [show ![p 0,p 1,p 2,p 3,p 4] = p by funext j; fin_cases j <;> rfl] at he
  exact he

theorem root_extension (five : FiveFlow) (G : Network V E) (t : Fin 5 → V)
    (strong : EdgeConnected (rooted G t) 5) (p : Fin 5 → ZMod 3)
    (nz : ∀ j, p j ≠ 0) (bal : ∑ j, p j = 0) : Extends G t p := by
  obtain ⟨j,hj⟩ := minority_index p nz bal
  let π := Equiv.swap 0 j
  have pi0 : π 0 = j := Equiv.swap_apply_left _ _
  have strong' : EdgeConnected (rooted G (t ∘ π)) 5 := by
    intro s hs ht
    have c := strong s hs ht
    rw [rooted_cut] at c ⊢
    rw [← Equiv.sum_comp π (fun i => changeCost (s (some (t i))) (s none))] at c
    exact c
  have pattern : p ∘ π = ![p j,-p j,-p j,-p j,-p j] := by
    have hk (k : Fin 5) (ne : k ≠ 0) : p (π k) = -p j :=
      hj _ (fun eq => ne (π.injective (eq.trans pi0.symm)))
    funext k
    fin_cases k
    · exact congrArg p pi0
    all_goals exact hk _ (by decide)
  have ext := specified_spoke five G (t ∘ π) strong' _ (nz j)
  rw [← pattern] at ext
  obtain ⟨g,ng,hg⟩ := ext
  refine ⟨g,ng,fun v => ?_⟩
  rw [← Equiv.sum_comp π (fun i => point (t i) (p i) v)]
  exact hg v


end Kochol
end Tfb

import TutteFlowBoundaryPotentialSystems.TfbCore
import TutteFlowBoundaryPotentialSystems.TfbPairDefs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb

/-- A family of edge-disjoint spanning trees, expressed by size and all cuts. -/
def TreePack {V E : Type} [Fintype V] (s t : E → V) (n : ℕ) : Prop :=
  ∃ F : Fin n → Finset E, (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧
    ∀ i, (F i).card + 1 = Fintype.card V ∧
      ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty →
        ∃ e ∈ F i, ¬ (s e ∈ S ↔ t e ∈ S)

namespace Packing

variable {V E I : Type}

def Spans (G : Network V E) (A : Finset E) : Prop :=
  ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty →
    ∃ e ∈ A, ¬ (G.src e ∈ S ↔ G.tgt e ∈ S)

def diff (G : Network V E) (f : V → ZMod 2) (e : E) : ZMod 2 :=
  f (G.src e) - f (G.tgt e)

/-- Every edge can be singled out by a binary cut. -/
def Forest (G : Network V E) (A : Finset E) : Prop :=
  ∀ e ∈ A, ∃ f, diff G f e = 1 ∧ ∀ j ∈ A, j ≠ e → diff G f j = 0

def Fibrewise (p : V → I) (d : V → ZMod 2) : Prop :=
  ∀ x y, p x = p y → d x = d y

theorem spans_iff (G : Network V E) (A : Finset E) :
    Spans G A ↔ ∀ d : V → ZMod 2, (∀ e ∈ A, diff G d e = 0) → ∀ x y, d x = d y := by
  classical
  constructor
  · intro h d hd x y
    by_contra ne
    obtain ⟨e,he,c⟩ := h {v | d v = d x} ⟨x,rfl⟩ ⟨y,Ne.symm ne⟩
    apply c
    change d (G.src e) = d x ↔ d (G.tgt e) = d x
    rw [sub_eq_zero.mp (hd e he)]
  · rintro h S ⟨x,hx⟩ ⟨y,hy⟩
    by_contra! hn
    let d : V → ZMod 2 := fun v => if v ∈ S then 1 else 0
    have z (e : E) (he : e ∈ A) : diff G d e = 0 := by
      unfold diff d
      rw [propext (hn e he), sub_self]
    have eq := h d z x y
    have hy' : y ∉ S := hy
    simp [d,hx,hy'] at eq

theorem forest_subset (G : Network V E) {A B : Finset E} (h : Forest G A) (sub : B ⊆ A) :
    Forest G B := by
  intro e he
  obtain ⟨f,hf,other⟩ := h e (sub he)
  exact ⟨f,hf,fun j hj => other j (sub hj)⟩

/-- Inserting a new edge across a cut avoiding the old forest preserves
independence. Correct old witness cuts by the new cut if necessary. -/
theorem forest_insert [DecidableEq E] (G : Network V E) (A : Finset E) (h : Forest G A)
    (e : E) (d : V → ZMod 2) (hd : diff G d e ≠ 0)
    (hz : ∀ j ∈ A, diff G d j = 0) : Forest G (insert e A) := by
  have unit : diff G d e = 1 := (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ hd
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl | mem
  · exact ⟨d,unit,fun j hj ne => hz j ((Finset.mem_insert.mp hj).resolve_left ne)⟩
  obtain ⟨f,hf,other⟩ := h i mem
  let g := fun v => f v - diff G f e * d v
  have dg (j : E) : diff G g j = diff G f j - diff G f e * diff G d j := by
    unfold diff g
    unfold diff
    ring
  refine ⟨g,by rw [dg, hz i mem, hf, mul_zero, sub_zero], ?_⟩
  intro j hj ne
  rcases Finset.mem_insert.mp hj with rfl | hm
  · rw [dg, unit, mul_one, sub_self]
  · rw [dg, hz j hm, mul_zero, sub_zero, other j hm ne]

/-- Supplying independent binary differences on selected edges, using only
cuts constant on the fibres of p. -/
theorem realize_differences (G : Network V E) (K : Finset E) (p : V → I)
    (units : ∀ e ∈ K, ∃ d, Fibrewise p d ∧ diff G d e = 1 ∧
      ∀ j ∈ K, j ≠ e → diff G d j = 0)
    (b : K → ZMod 2) :
    ∃ f, Fibrewise p f ∧ ∀ e : K, diff G f e = b e := by
  classical
  choose c hc hz ho using fun e : K => units e e.property
  let f := fun v => ∑ e : K, b e * c e v
  refine ⟨f, fun x y h => Finset.sum_congr rfl (fun e _ => by rw [hc e x y h]), ?_⟩
  intro e
  have eq : diff G f e = ∑ j : K, b j * diff G (c j) e := by
    simp [diff, f, mul_sub, Finset.sum_sub_distrib]
  rw [eq, Fintype.sum_eq_single e]
  · rw [hz, mul_one]
  · intro j ne
    rw [ho j e e.property (fun u => ne (Subtype.ext u.symm)), mul_zero]

variable [Fintype I] [Nonempty V]

/-- Count binary labellings. Equality forces all null labellings of the
forest to be constant, hence the forest is connected. -/
theorem rank_bound (G : Network V E) (A K : Finset E) (sub : K ⊆ A)
    (p : V → I) (hp : Function.Surjective p)
    (units : ∀ e ∈ K, ∃ d, Fibrewise p d ∧ diff G d e = 1 ∧
      ∀ j ∈ K, j ≠ e → diff G d j = 0)
    (null : ∀ d, (∀ e ∈ A, diff G d e = 0) → Fibrewise p d) :
    K.card + 1 ≤ Fintype.card I ∧ (K.card + 1 = Fintype.card I → Spans G A) := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  choose f hf df using fun b => realize_differences G K p units b
  let code (z : (K → ZMod 2) × ZMod 2) (i : I) :=
    f z.1 (Function.surjInv hp i) + z.2
  have eval (z) (x : V) : code z (p x) = f z.1 x + z.2 := by
    unfold code
    rw [hf z.1 _ x (Function.surjInv_eq hp _)]
  have decode (z) (e : K) : diff G (code z ∘ p) e = z.1 e := by
    simp only [diff, Function.comp_apply, eval, add_sub_add_right_eq_sub]
    exact df z.1 e
  have inj : Function.Injective code := by
    rintro ⟨b,x⟩ ⟨c,y⟩ eq
    have bc : b = c := by
      funext e
      have h := decode (b,x) e
      rw [eq, decode] at h
      exact h.symm
    subst c
    have e := congrFun eq (p v)
    rw [eval, eval] at e
    exact Prod.ext rfl (add_left_cancel e)
  have dom : Fintype.card ((K → ZMod 2) × ZMod 2) = 2 ^ (K.card + 1) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, ZMod.card, pow_succ]
  have cod : Fintype.card (I → ZMod 2) = 2 ^ Fintype.card I := by
    rw [Fintype.card_fun, ZMod.card]
  constructor
  · have le := Fintype.card_le_of_injective code inj
    rw [dom,cod] at le
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le
  · intro tight
    have surj := ((Fintype.bijective_iff_injective_and_card code).mpr
      ⟨inj, by rw [dom,cod,tight]⟩).2
    apply (spans_iff G A).mpr
    intro d dz x y
    have lookup (g : V → ZMod 2) (hg : Fibrewise p g) :
        ∃ z, code z ∘ p = g := by
      obtain ⟨z,ez⟩ := surj (g ∘ Function.surjInv hp)
      refine ⟨z, ?_⟩
      rw [ez]
      exact funext fun i => hg _ i (Function.surjInv_eq hp _)
    obtain ⟨z,ez⟩ := lookup d (null d dz)
    obtain ⟨w,ew⟩ := lookup 0 (fun _ _ _ => rfl)
    have first : z.1 = w.1 := by
      funext e
      rw [← decode, ← decode w, ez, ew, dz _ (sub e.property)]
      simp [diff]
    have relation (u : V) : d u = -w.2 + z.2 := by
      have g : f w.1 u + w.2 = 0 := (eval w u).symm.trans (congrFun ew u)
      rw [← ez, Function.comp_apply, eval, first, eq_neg_of_add_eq_zero_left g]
    rw [relation, relation]

/-- A connected set must cross any r-block partition at least r - 1 times. -/
theorem spanning_lower (G : Network V E) (A K : Finset E) (h : Spans G A)
    (p : V → I) (hp : Function.Surjective p)
    (cover : ∀ e ∈ A, p (G.src e) ≠ p (G.tgt e) → e ∈ K) :
    Fintype.card I ≤ K.card + 1 := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  let code (d : I → ZMod 2) : (K → ZMod 2) × ZMod 2 :=
    (fun e => diff G (d ∘ p) e, d (p v))
  have inj : Function.Injective code := by
    intro u w eq
    let d := fun x => u (p x) - w (p x)
    have hz (e : E) (he : e ∈ A) : diff G d e = 0 := by
      by_cases h' : p (G.src e) = p (G.tgt e)
      · simp [diff, d, h']
      have same : diff G (u ∘ p) e = diff G (w ∘ p) e :=
        congrFun (congrArg Prod.fst eq) ⟨e, cover e he h'⟩
      have calc_eq : diff G d e = diff G (u ∘ p) e - diff G (w ∘ p) e := by
        simp only [diff, d, Function.comp_apply]
        abel
      rw [calc_eq, same, sub_self]
    have dv : d v = 0 := sub_eq_zero.mpr (congrArg Prod.snd eq)
    funext i
    obtain ⟨x,rfl⟩ := hp i
    exact sub_eq_zero.mp (((spans_iff G A).mp h d hz x v).trans dv)
  have le := Fintype.card_le_of_injective code inj
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, ZMod.card,
    ← pow_succ] at le
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le

theorem tree_size [Fintype V] (G : Network V E) (A : Finset E) (h : Forest G A)
    (conn : Spans G A) : A.card + 1 = Fintype.card V := by
  refine le_antisymm ?_ (spanning_lower G A A conn id Function.surjective_id
    (fun _ he _ => he))
  refine (rank_bound G A A (Finset.Subset.refl _) id Function.surjective_id ?_ ?_).1
  · intro e he
    obtain ⟨d,h₁,h₂⟩ := h e he
    exact ⟨d, fun _ _ h => congrArg d h, h₁, h₂⟩
  · exact fun d _ _ _ h => congrArg d h

end Packing

end Tfb

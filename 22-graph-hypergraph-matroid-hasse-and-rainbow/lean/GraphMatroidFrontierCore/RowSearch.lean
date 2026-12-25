import GraphMatroidFrontierCore.Coordinates
import Mathlib.Tactic.Tauto

namespace GraphMatroidFrontier
open Function
variable {X : Type} [DecidableEq X] (opn : X → X → X)

def Clear (rows : List X) (c s : List X) (f : X → X) : Prop :=
  (∀ x, x ∉ rows → f x = x) ∧
  (∀ x ∈ rows, f x ∉ c ∧ opn x (f x) ∉ s) ∧
  (∀ x ∈ rows, ∀ y ∈ rows, f x = f y ∨ opn x (f x) = opn y (f y) → x = y)

def search (cols : List X) : List X → List X → List X → ℕ
  | [],_,_ => 1
  | x::xs,c,s => (cols.map fun y =>
      if y ∈ c ∨ opn x y ∈ s then 0 else search cols xs (y::c) (opn x y::s)).sum

theorem splitClear (x y : X) (xs c s : List X) (hn : x ∉ xs)
    (ok : ¬ (y ∈ c ∨ opn x y ∈ s)) :
    Nat.card {f : Subtype (Clear opn (x::xs) c s) // f.val x = y} =
    Nat.card (Subtype (Clear opn xs (y::c) (opn x y::s))) := by
  let fw := fun f : X → X => update f x x
  let bw := fun f : X → X => update f x y
  have hfw (f : X → X) (hf : Clear opn (x::xs) c s f) (hx : f x = y) :
      Clear opn xs (y::c) (opn x y::s) (fw f) := by
    subst y
    refine ⟨fun z hz => ?_,fun z hz => ?_,fun z hz w hw he => ?_⟩
    · by_cases e : z = x
      · subst z; simp [fw]
      rw [show fw f z = f z by simp [fw,e]]
      exact hf.1 z (by simp [e,hz])
    · have ne : z ≠ x := fun e => hn (e ▸ hz)
      have ha := hf.2.1 z (List.mem_cons_of_mem _ hz)
      have hb := mt (hf.2.2 z (List.mem_cons_of_mem _ hz) x (by simp)) ne
      simp only [fw,update_of_ne ne,List.mem_cons]
      tauto
    · have a : z ≠ x := fun e => hn (e ▸ hz)
      have b : w ≠ x := fun e => hn (e ▸ hw)
      apply hf.2.2 z (List.mem_cons_of_mem _ hz) w (List.mem_cons_of_mem _ hw)
      simpa [fw,a,b] using he
  have hbw (f : X → X) (hf : Clear opn xs (y::c) (opn x y::s) f) :
      Clear opn (x::xs) c s (bw f) := by
    have edge (z : X) (hz : z ∈ xs) :
        bw f z ≠ y ∧ bw f z ∉ c ∧ opn z (bw f z) ≠ opn x y ∧ opn z (bw f z) ∉ s := by
      have a : z ≠ x := fun e => hn (e ▸ hz)
      simpa [bw,a, and_assoc] using hf.2.1 z hz
    refine ⟨fun z hz => ?_,fun z hz => ?_,fun z hz w hw he => ?_⟩
    · simp at hz
      simp [bw,hz.1,hf.1 _ hz.2]
    · rcases List.mem_cons.mp hz with rfl|hz
      · simp [bw,not_or.mp ok]
      exact ⟨(edge z hz).2.1,(edge z hz).2.2.2⟩
    · rcases List.mem_cons.mp hz with rfl|hzs <;> rcases List.mem_cons.mp hw with rfl|hw
      · rfl
      · have h := edge w hw
        simp only [bw,update_self] at he h
        grind
      · have h := edge z hzs
        simp only [bw,update_self] at he h
        grind
      · have a : z ≠ x := fun e => hn (e ▸ hzs)
        have b : w ≠ x := fun e => hn (e ▸ hw)
        apply hf.2.2 z hzs w hw
        simpa [bw,a,b] using he
  apply Nat.card_congr
  exact {
    toFun := fun f => ⟨_,hfw _ f.val.property f.property⟩
    invFun := fun f => ⟨⟨_,hbw _ f.property⟩,by simp [bw]⟩
    left_inv := fun f => by
      refine Subtype.ext (Subtype.ext ?_)
      change bw (fw f.val.val) = f.val.val
      simp [bw,fw,← f.property]
    right_inv := fun f => by
      refine Subtype.ext ?_
      change fw (bw f.val) = f.val
      simp only [fw,bw,update_idem]
      exact (congrArg (fun a => update f.val x a) (f.property.1 x hn).symm).trans (update_eq_self x _) }

theorem searchCount [Finite X] (cols : List X) (nd : cols.Nodup) (all : ∀ y, y ∈ cols)
    (xs c s : List X) (hd : xs.Nodup) :
    Nat.card (Subtype (Clear opn xs c s)) = search opn cols xs c s := by
  induction xs generalizing c s with
  | nil =>
    have h : Clear opn [] c s = fun f => f = id := by
      funext f; simp [Clear,funext_iff]
    rw [h,search]
    simp
  | cons x xs ih =>
    have := Fintype.ofFinite X
    let f := fun l : Subtype (Clear opn (x::xs) c s) => l.val x
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma,search,
      ← List.sum_toFinset _ nd,show cols.toFinset = Finset.univ by ext; simp [all]]
    apply Finset.sum_congr rfl
    intro y _
    split
    · next bad =>
      have : IsEmpty {l // f l = y} := by
        refine ⟨fun l => ?_⟩
        have ha := l.val.property.2.1 x (by simp)
        rw [← l.property] at bad
        exact bad.elim ha.1 ha.2
      exact Nat.card_of_isEmpty
    · next ok =>
      exact (splitClear opn x y xs c s (List.nodup_cons.mp hd).1 ok).trans
        (ih _ _ (List.nodup_cons.mp hd).2)

theorem searchAll [Finite X] (cols : List X) (nd : cols.Nodup) (all : ∀ y, y ∈ cols) :
    Nat.card {f : X → X // Injective f ∧ Injective fun x => opn x (f x)} =
    search opn cols cols [] [] := by
  rw [← searchCount opn cols nd all cols [] [] nd]
  congr 2
  funext f
  simp only [Clear,all,List.not_mem_nil,not_true_eq_false,not_false_eq_true,IsEmpty.forall_iff,
    implies_true,true_and,and_self,forall_const]
  unfold Injective
  grind

end GraphMatroidFrontier

import TotalColoringConjecture.TccList

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TotalColoringConjecture

abbrev Site := Fin 4 × Fin 5

def port (i j : Fin 4) : Site := (i,j.castSucc)
def first (i : Fin 4) : Site := port i i
def second (i : Fin 4) : Site := (i,4)

def terminal (x : Site) : Bool := decide (x.2.val < 4 ∧ x.2.val ≠ x.1.val)

def joinSite (x y : Site) : Bool :=
  if x.1 = y.1 then terminal x != terminal y
  else decide (x.2.val = y.1.val ∧ y.2.val = x.1.val)

def noel : SimpleGraph Site where
  Adj x y := joinSite x y
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

def label (x : Site) : ℕ :=
  if terminal x then
    match x.1.val, x.2.val with
    | 0,1 | 1,3 | 2,1 | 3,0 => 1
    | 0,2 | 1,2 | 2,3 | 3,1 => 2
    | _,_ => 0
  else 3

def bond (x y : Site) : ℕ :=
  if x.1 = y.1 then
    let t := if terminal x then x else y
    let p := if terminal x then y else x
    (label t + if p.2.val = 4 then 2 else 1)%3
  else 3

def omitted (i j : Fin 4) : ℕ :=
  if i = j then i.val else
  match i.val,j.val with
  | 0,1 | 1,0 => 2
  | 1,2 | 2,1 => 3
  | 2,3 | 3,2 => 0
  | 3,0 | 0,3 => 1
  | _,_ => 4

def four (a : ℕ) := (Finset.range 5).erase a

theorem fourSize {a : ℕ} (h : a < 5) : (four a).card = 4 := by
  have := Finset.card_erase_add_one (Finset.mem_range.mpr h)
  rw [Finset.card_range] at this
  unfold four
  omega

theorem omitLt : ∀ i j, omitted i j < 5 := by decide +kernel
theorem omitSym : ∀ i j, omitted i j = omitted j i := by decide +kernel

def noelLists : Lists Site 4 where
  vert x := four x.1.val
  edge x y := four (omitted x.1 y.1)
  sym x y := congrArg four (omitSym _ _)
  vs x := (fourSize (by omega : x.1.val < 5)).ge
  es x y := (fourSize (omitLt _ _)).ge

set_option maxHeartbeats 2000000 in
theorem noelFour : Valid noel 4 label bond := by
  constructor
  · constructor
    · exact (by decide +kernel : ∀ x y, joinSite x y → bond x y = bond y x)
    · exact (by decide +kernel : ∀ x y, joinSite x y → label x ≠ label y)
    · exact (by decide +kernel : ∀ x y, joinSite x y → label x ≠ bond x y)
    · exact (by decide +kernel : ∀ x y z, joinSite x y → joinSite x z → bond x y = bond x z → y = z)
  · decide +kernel
  · exact (by decide +kernel : ∀ x y, joinSite x y → bond x y < 4)

theorem noelCubic : ∀ x, deg noel x = 3 := by
  let : DecidableRel noel.Adj := fun x y => inferInstanceAs (Decidable (joinSite x y = true))
  intro x
  rw [deg_eq]
  exact (by decide +kernel : ∀ y, noel.degree y = 3) x

theorem noelExact : Exact noel 4 := by
  classical
  refine ⟨⟨label,bond,noelFour⟩,fun k t => ?_⟩
  have q := t.star (first 0)
  rwa [← deg_eq,noelCubic] at q

theorem ports : ∀ i j : Fin 4, i ≠ j → joinSite (first i) (port i j) ∧
    joinSite (second i) (port i j) ∧ joinSite (port i j) (port j i) := by decide +kernel

theorem portInj {i j k : Fin 4} (h : port i j = port i k) : j = k :=
  Fin.ext (congrArg (fun x : Site => x.2.val) h)

theorem fiveCover {a b c d e z : ℕ} (h : a < 5) (i : b < 5) (j : c < 5) (k : d < 5)
    (l : e < 5) (m : z < 5) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e) :
    z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e := by
  have q : ({a,b,c,d,e} : Finset ℕ) = Finset.range 5 := by
    apply Finset.eq_of_subset_of_card_le
    · intro x t
      simp only [Finset.mem_insert,Finset.mem_singleton] at t
      rw [Finset.mem_range]
      omega
    · simp [Finset.card_insert_of_notMem,ab,ac,ad,ae,bc,bd,be,cd,ce,de]
  have t : z ∈ ({a,b,c,d,e} : Finset ℕ) := q.symm ▸ Finset.mem_range.mpr m
  simpa using t

end TotalColoringConjecture

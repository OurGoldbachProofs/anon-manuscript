import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace NumberFieldTwoTorsionV5.SharedPrime

open Module LinearMap

/-- The last ray-class correction contributes a valuation row outside
the previous span. One of the two permitted unit rows works. -/
theorem last_row {K E : Type} [Field K] [AddCommGroup E] [Module K E]
    (S : Submodule K E) (u v : E) (fresh : v ∉ S) : u ∉ S ∨ u+v ∉ S := by
  by_cases h : u ∈ S
  · right
    exact fun e => fresh (by simpa using S.sub_mem e h)
  · exact Or.inl h

/-- Independence of the four groups of rows by restriction to the kernel,
then to the original space, then to the auxiliary generators, and finally
to the generator of the product ideal. -/
theorem triangular_rows {E A B C D : Type} [AddCommGroup E]
    [Zero A] [Zero B] [Zero C] [Zero D]
    (f : A → E) (g : B → E) (h : C → E) (j : D → E)
    (fz : f 0 = 0) (gz : g 0 = 0) (hz : h 0 = 0)
    (kernel : ∀ a b c d, f a + g b + h c + j d = 0 → a = 0)
    (original : ∀ b c d, g b + h c + j d = 0 → b = 0)
    (generators : ∀ c d, h c + j d = 0 → c = 0)
    (productRow : ∀ d, j d = 0 → d = 0)
    (a : A) (b : B) (c : C) (d : D) (rel : f a + g b + h c + j d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have ha := kernel a b c d rel
  rw [ha,fz,zero_add] at rel
  have hb := original b c d rel
  rw [hb,gz,zero_add] at rel
  have hc := generators c d rel
  rw [hc,hz,zero_add] at rel
  exact ⟨ha,hb,hc,productRow d rel⟩

/-- Two proper subspaces cannot cover the space. -/
theorem two_avoid {K E : Type} [Field K] [AddCommGroup E] [Module K E]
    (B D : Submodule K E) (b : B ≠ ⊤) (d : D ≠ ⊤) : ∃ x, x ∉ B ∧ x ∉ D := by
  obtain ⟨x,hx⟩ : ∃ x, x ∉ B := by
    by_contra! h
    exact b (eq_top_iff.mpr fun x _ => h x)
  obtain ⟨y,hy⟩ : ∃ y, y ∉ D := by
    by_contra! h
    exact d (eq_top_iff.mpr fun y _ => h y)
  by_cases h : x ∈ D
  · by_cases k : y ∈ B
    · refine ⟨x+y, fun e => hx ?_, fun e => hy ?_⟩
      · simpa using B.sub_mem e k
      · simpa using D.sub_mem e h
    · exact ⟨y,k,hy⟩
  · exact ⟨x,hx,h⟩

theorem partition_exists (r u : Nat) (deg : 2 ≤ r+2*u) :
    ∃ a b : Nat, a+b = r ∧ a < r+u ∧ b < r+u := by
  by_cases h : u = 0
  · exact ⟨1,r-1,by omega⟩
  · exact ⟨0,r,by omega⟩

/-- The sums of the two global columns lie in the dual intersection.
When the local diagonal space is balanced, its intersection number agrees
with that of its orthogonal complement. -/
theorem balanced_dual {K E : Type} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] (H : LinearMap.BilinForm K E) (nd : H.Nondegenerate)
    (G D : Submodule K E) (self : H.orthogonal G = G)
    (balance : finrank K G + finrank K D = finrank K E) :
    finrank K (G ⊓ H.orthogonal D : Submodule K E) =
      finrank K (G ⊓ D : Submodule K E) := by
  have eq : H.orthogonal (G ⊔ D) = H.orthogonal G ⊓ H.orthogonal D := by
    refine le_antisymm (le_inf (BilinForm.orthogonal_le le_sup_left)
      (BilinForm.orthogonal_le le_sup_right)) ?_
    intro x hx z hz
    obtain ⟨g,hg,d,hd,rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add, LinearMap.add_apply, hx.1 g hg, hx.2 d hd, add_zero]
  rw [self] at eq
  rw [← eq, BilinForm.finrank_orthogonal nd]
  have := G.finrank_sup_add_finrank_inf_eq D
  omega

/-- A unit flip at one odd valuation of the generator prevents two lifts.
The first equation is the reciprocity input on a difference of lifts. -/
theorem choose_endpoint {X Y : Type} [Zero Y] [One Y] [NeZero (1 : Y)]
    (lift : Bool → X → Prop) (pair : X → X → Y)
    (global : ∀ x y, pair x y = 0)
    (localFlip : ∀ x y, lift false x → lift true y → pair x y = 1) :
    ∃ z, ∀ x, ¬lift z x := by
  by_cases h : ∃ x, lift false x
  · obtain ⟨x,hx⟩ := h
    exact ⟨true,fun y hy => one_ne_zero ((localFlip x y hx hy).symm.trans (global x y))⟩
  · exact ⟨false,fun x hx => h ⟨x,hx⟩⟩

def accepts {L P : Type} (s : L → Bool → P → Nat) (l : L) : Prop :=
  ∃ z p, s l z p ≤ 1

/-- The rank budget counts one dependence among the new evaluation rows
on each side, and all choices of private bits are universally quantified. -/
theorem obstruction {L P Q : Type} (s : L → Bool → P → Nat) (t : L → Bool → Q → Nat)
    (r u g j k m n : Nat) (a b : L → Nat)
    (positive : 1 ≤ m ∧ 1 ≤ n) (rows : m+n = r+2*u)
    (signs : ∀ l, a l+b l = r)
    (split : ∀ l p, 2 ≤ s l false p)
    (left : ∀ l p, r+u+g+j+1 ≤ s l true p + (g+a l+j+1+(m-1)))
    (right : ∀ l q, r+u+g+k+1 ≤ t l true q + (g+b l+k+(n-1)))
    (w : L) (pw : P) (qw : Q) (first : s w true pw = 1) (second : t w false qw = 1) :
    (∃ l, accepts s l ∧ accepts t l) ∧
      ¬ ∃ l z p q, s l z p ≤ 1 ∧ t l z q ≤ 1 := by
  refine ⟨⟨w,⟨true,pw,first.le⟩,⟨false,qw,second.le⟩⟩,?_⟩
  rintro ⟨l,z,p,q,hs,ht⟩
  cases z
  · have := split l p
    omega
  · have := signs l
    have h := left l p
    have k' := right l q
    omega

theorem rational :
    ((0 ||| 174 : Nat) &&& (125 ||| 80)) ≠ 0 ∧
    ((0 : Nat) &&& 125) = 0 ∧ ((174 : Nat) &&& 80) = 0 ∧
    37376 + 146 = 2*73*257 ∧ 135488 + 29 = 29*4673 ∧
    16*(37376*146*37522)^2 = 670784926230384008495104 ∧
    16*(135488*29*135517)^2 = 4536335850130035360464896 := by decide +kernel

end NumberFieldTwoTorsionV5.SharedPrime

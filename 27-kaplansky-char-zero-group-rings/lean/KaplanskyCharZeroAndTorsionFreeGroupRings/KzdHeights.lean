import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdUnique
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Finset.Max

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

variable {G : Type*} [Group G]

def varyingP (A : Finset G) (f : G → ℤ) := ∃ a ∈ A, ∃ b ∈ A, f a ≠ f b

def separatesP (A B : Finset G) :=
  ∃ f g : G → ℤ, (varyingP A f ∨ varyingP B g) ∧
    ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ A, ∀ d ∈ B, a*b=c*d → f a+g b=f c+g d

def onePair (A B : Finset G) := ∃ a ∈ A, ∃ b ∈ B, UniqueMul A B a b

omit [Group G] in
theorem maxDrop {A : Finset G} {f : G → ℤ} (h : varyingP A f) (z : ℤ) :
    (A.filter (fun x => f x = z)).card < A.card := by
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _,fun h' => ?_⟩
  obtain ⟨x,hx,y,hy,n⟩ := h
  exact n (((Finset.mem_filter.mp (h' hx)).2).trans (Finset.mem_filter.mp (h' hy)).2.symm)

theorem maxDescent (n : ℕ) (A B : Finset G) (a : A.Nonempty) (b : B.Nonempty)
    (e : A.card + B.card = n) (h : separatesP A B)
    (ih : ∀ m < n, ∀ C D : Finset G, C.Nonempty → D.Nonempty → C.card+D.card=m → onePair C D) :
    onePair A B := by
  obtain ⟨f,g,split',con⟩ := h
  obtain ⟨x,hx,mx⟩ := A.exists_max_image f a
  obtain ⟨y,hy,my⟩ := B.exists_max_image g b
  let C := A.filter fun i => f i = f x
  let D := B.filter fun i => g i = g y
  have ca : C.card ≤ A.card := Finset.card_filter_le _ _
  have db : D.card ≤ B.card := Finset.card_filter_le _ _
  have p : C.card+D.card<n := by
    rcases split' with l|r
    · have lt : C.card < A.card := maxDrop l _
      omega
    · have lt : D.card < B.card := maxDrop r _
      omega
  obtain ⟨u,hu,v,hv,k⟩ := ih _ p C D ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
    ⟨y,Finset.mem_filter.mpr ⟨hy,rfl⟩⟩ rfl
  obtain ⟨au,fu⟩ := Finset.mem_filter.mp hu
  obtain ⟨bv,gv⟩ := Finset.mem_filter.mp hv
  refine ⟨u,au,v,bv,?_⟩
  intro s t hs ht eq
  have hh := con s hs t ht u au v bv eq
  have h1 := mx s hs
  have h2 := my t ht
  exact k (Finset.mem_filter.mpr ⟨hs,by omega⟩) (Finset.mem_filter.mpr ⟨ht,by omega⟩) eq

end KaplanskyCharZeroAndTorsionFreeGroupRings

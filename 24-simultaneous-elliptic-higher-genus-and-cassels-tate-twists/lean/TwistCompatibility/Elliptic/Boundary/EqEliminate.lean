import TwistCompatibility.Elliptic.Boundary.EqQuadrics

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary.EqNine
open Matrix
open TwistCompatibility.Upstream.Frequency

variable {K : Type} [Field K] {a b n m g l k : ℕ}

def reduce (C : Coordinates K n b m g l) (z : Args K n b) : Args K n m :=
  (z.1,z.2.1,C.free z.2.2.1,C.free z.2.2.2)

def restore (C : Coordinates K n b m g l) (f h : Col K l) (z : Args K n m) : Args K n b :=
  (z.1,z.2.1,C.lift z.1 z.2.2.1 f,C.lift z.2.1 z.2.2.2 h)

namespace Problem
variable (A : Problem K a b n k) (C : Coordinates K n b m g l)
  (f h : Col K l) (d e : Col K g)

def parametrizes (c : Col K a) : Prop :=
  ∀ x u, A.U *ᵥ x + A.W *ᵥ u = c ↔
    C.Y *ᵥ x = d ∧ C.piv u = C.L *ᵥ x + C.S *ᵥ C.free u + f

variable [CharP K 2]

set_option maxHeartbeats 500000 in
theorem upper_equation (x y : Col K n) (u v : Col K b) (i : Fin n)
    (hu : C.piv u = C.L *ᵥ x + C.S *ᵥ C.free u + f)
    (hv : C.piv v = C.L *ᵥ y + C.S *ᵥ C.free v + h) :
    localForm A.D (A.upper i) (x i) (y i) (A.input x u A.tx i) (A.input y v A.ty i) =
      (A.system C f h d e).top (reduce C (x,y,u,v)) i := by
  rw [A.replace_input C f x u A.tx hu,A.replace_input C h y v A.ty hv]
  let z := (A.G' C *ᵥ x) i
  let w := (A.G' C *ᵥ y) i
  let a₁ := ((A.N C)ᵀ *ᵥ C.free u) i + A.shift C f A.tx i
  let a₂ := ((A.N C)ᵀ *ᵥ C.free v) i + A.shift C h A.ty i
  simp only [Pi.add_apply,add_assoc]
  rw [localForm,quad A.D _ _ _ (x i) (y i) z w a₁ a₂ rfl rfl rfl rfl]
  simp [A.upper_one,System.top,System.model,Model.front,system,reduce,topX,topY,a₁,a₂,
    z,w,mul_add,add_pow_char]
  ring

theorem free_equation (x y : Col K n) (u v : Col K b) (j : Fin m) :
    A.bottom (x,y,u,v) (C.e (.inr j)) ↔
      ((A.Bf C *ᵥ x) j ≠ C.free A.bx j ∨ (A.Bf C *ᵥ y) j ≠ C.free A.by' j) ∧
      (A.system C f h d e).bottom (reduce C (x,y,u,v)) j = 0 := by
  rw [A.lower_equation]
  rfl

theorem pivot_equation (x y : Col K n) (u v : Col K b) (i : Fin l)
    (hu : C.piv u = C.L *ᵥ x + C.S *ᵥ C.free u + f)
    (hv : C.piv v = C.L *ᵥ y + C.S *ᵥ C.free v + h) :
    A.bottom (x,y,u,v) (C.e (.inl i)) ↔
      ((A.Bp C *ᵥ x) i ≠ C.piv A.bx i ∨ (A.Bp C *ᵥ y) i ≠ C.piv A.by' i) ∧
      (A.system C f h d e).pivot (reduce C (x,y,u,v)) i = 0 := by
  rw [A.lower_equation]
  apply and_congr_right
  intro _
  have hu' : u (C.e (.inl i)) = _ := congrFun hu i
  have hv' : v (C.e (.inl i)) = _ := congrFun hv i
  rw [hu',hv']
  apply iff_of_eq
  congr 1
  have hx : (A.Bp C *ᵥ x) i = (A.B *ᵥ x) (C.e (.inl i)) := rfl
  have hy : (A.Bp C *ᵥ y) i = (A.B *ᵥ y) (C.e (.inl i)) := rfl
  simp [System.pivot,system,reduce,pivX,pivY,hx,hy,Coordinates.piv]
  ring

theorem all_equations (x y : Col K n) (u v : Col K b)
    (hu : C.piv u = C.L *ᵥ x + C.S *ᵥ C.free u + f)
    (hv : C.piv v = C.L *ᵥ y + C.S *ᵥ C.free v + h) :
    let z := reduce C (x,y,u,v)
    let F := A.system C f h d e
    ((∀ i, localForm A.D (A.upper i) (x i) (y i) (A.input x u A.tx i)
        (A.input y v A.ty i) = 0) ∧ ∀ j, A.bottom (x,y,u,v) j) ↔
      ((∀ j, (A.Bf C *ᵥ x) j ≠ C.free A.bx j ∨ (A.Bf C *ᵥ y) j ≠ C.free A.by' j) ∧
       (∀ i, (A.Bp C *ᵥ x) i ≠ C.piv A.bx i ∨ (A.Bp C *ᵥ y) i ≠ C.piv A.by' i)) ∧
       F.top z = 0 ∧ F.bottom z = 0 ∧ F.pivot z = 0 := by
  intro z F
  have hl : (∀ j, A.bottom (x,y,u,v) j) ↔
      (∀ i, A.bottom (x,y,u,v) (C.e (.inl i))) ∧ (∀ j, A.bottom (x,y,u,v) (C.e (.inr j))) := by
    rw [← C.e.forall_congr_right,Sum.forall]
  simp only [hl,A.upper_equation C f h d e x y u v _ hu hv,
    A.pivot_equation C f h d e x y u v _ hu hv,A.free_equation C f h d e,
    forall_and,funext_iff,Pi.zero_apply,z,F]
  tauto

variable (hx : A.parametrizes C f d A.cx) (hy : A.parametrizes C h e A.cy)

include hx hy in
theorem reduce_iff (z : Args K n b) :
    A.solutions z ↔ restore C f h (reduce C z) = z ∧
      (A.system C f h d e).good (reduce C z) := by
  rcases z with ⟨x,y,u,v⟩
  rw [solutions]
  rw [hx,hy]
  constructor
  · rintro ⟨⟨h₁,hu⟩,⟨h₂,hv⟩,h₃⟩
    obtain ⟨hm,h₄⟩ := (A.all_equations C f h d e x y u v hu hv).mp h₃
    exact ⟨by simp [restore,reduce,C.recover hu,C.recover hv],⟨h₁,h₂,hm⟩,h₄⟩
  · rintro ⟨he,⟨h₁,h₂,hm⟩,h₃⟩
    simp only [restore,reduce,Prod.mk.injEq,true_and] at he
    have hu := C.lift_piv x (C.free u) f
    have hv := C.lift_piv y (C.free v) h
    rw [he.1] at hu
    rw [he.2] at hv
    exact ⟨⟨h₁,hu⟩,⟨h₂,hv⟩,(A.all_equations C f h d e x y u v hu hv).mpr ⟨hm,h₃⟩⟩

include hx hy in
def equivalence :
    {z // A.solutions z} ≃ {z // (A.system C f h d e).good z} :=
  let eq := A.reduce_iff C f h d e hx hy
  let inv : ∀ z, reduce C (restore C f h z) = z := fun z => by
    simp [reduce,restore,C.lift_free]
  { toFun := fun z => ⟨reduce C z.val,((eq _).mp z.property).2⟩
    invFun := fun z => ⟨restore C f h z.val,(eq _).mpr (by rw [inv];exact ⟨rfl,z.property⟩)⟩
    left_inv := fun z => Subtype.ext ((eq _).mp z.property).1
    right_inv := fun z => Subtype.ext (inv _) }

end Problem
end TwistCompatibility.Elliptic.Boundary.EqNine

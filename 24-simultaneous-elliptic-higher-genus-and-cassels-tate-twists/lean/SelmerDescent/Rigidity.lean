import SelmerDescent.Weil
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.Rigidity

/-- A two by two matrix in row order. -/
abbrev M := F × F × F × F

def H : M := (0,0,0,1)
def U : M := (0,1,0,0)
def L : M := (1,1,1,1)

def matMul (x y : M) : M :=
  let (a,b,c,d) := x
  let (p,q,r,s) := y
  (a*p+b*r,a*q+b*s,c*p+d*r,c*q+d*s)

def tr (x : M) : F := x.1 + x.2.2.2

def bracket (x y : M) : M :=
  let (a,b,c,d) := x
  let (p,q,r,s) := y
  (b*r+c*q, (a+d)*q+(p+s)*b, (a+d)*r+(p+s)*c, b*r+c*q)

lemma commutator (x y : M) : bracket x y = matMul x y + matMul y x := by
  obtain ⟨a,b,c,d⟩ := x
  obtain ⟨p,q,r,s⟩ := y
  simp [bracket,matMul,Prod.mk_add_mk]
  constructor
  · calc
      _ = b*r+c*q + (a*p+a*p) := by rw [twice,add_zero]
      _ = _ := by ring
  refine ⟨by ring,by ring,?_⟩
  calc
    _ = b*r+c*q + (d*s+d*s) := by rw [twice,add_zero]
    _ = _ := by ring

def lead (α β : F) : M := (α+β) • U + L
def differential (o α β : F) (a b z : M) : M :=
  α • b + β • (bracket a U + bracket H b + o • b) + z

def seven (o α β : F) (a b z : M) : M :=
  let w := differential o α β a b z
  w + bracket H w + o • w + bracket a (lead α β)

def thirteen (o α β : F) (a b z : M) : M :=
  bracket U (differential o α β a b z) + bracket b (lead α β)

def Inner (o : F) (a b z : M) : Prop :=
  ∃ x : M, a = bracket H x + o • x ∧ b = bracket U x ∧ z = bracket L x

lemma centralizers (b z : M) (hb : bracket U b = 0) (hz : bracket L z = 0) :
    ∃ u v i j : F, b = (u,v,0,u) ∧ z = (i,j,j,i) := by
  obtain ⟨u,v,c,d⟩ := b
  obtain ⟨i,j,k,l⟩ := z
  simp [bracket,U,L,twice,Prod.mk_eq_zero] at hb hz
  refine ⟨u,v,i,j,?_⟩
  simp only [Prod.mk.injEq]
  grind

theorem tangent (o α β γ δ : F) (a b z : M)
    (ha : bracket H a + o • a = a) (hb : bracket U b = 0) (hz : bracket L z = 0)
    (f₇ : seven o α β a b z = 0) (f₁₃ : thirteen o γ δ a b z = 0)
    (f₃ : o = 0 → tr (matMul a U + matMul H b) = 0) : Inner o a b z := by
  obtain ⟨u,v,i,j,rfl,rfl⟩ := centralizers _ _ hb hz
  obtain ⟨r,p,q,s⟩ := a
  have e := congrArg (fun x : M => x.1) f₁₃
  have h := congrArg (fun x : M => x.2.2.1) f₇
  have g := congrArg (fun x : M => x.1) f₇
  rcases (by decide : ∀ w : F, w = 0 ∨ w = 1) o with rfl|rfl
  · specialize f₃ rfl
    refine ⟨(0,p,q,v),?_⟩
    simp [seven,thirteen,differential,lead,bracket,H,U,L,matMul,tr,twice,
      Prod.mk_add_mk] at ha e g f₃ ⊢
    grind
  refine ⟨(r,i+u,u,s),?_⟩
  simp [seven,thirteen,differential,lead,bracket,H,U,L,twice,
    Prod.mk_add_mk] at ha e h ⊢
  grind

end SelmerDescent.Rigidity

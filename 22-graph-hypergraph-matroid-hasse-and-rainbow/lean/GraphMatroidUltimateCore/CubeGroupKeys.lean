import GraphMatroidUltimateCore.CubeGroupSpill

namespace GraphMatroidUltimate
open GraphMatroidFrontier Function
noncomputable section

structure CubeKey (F : Type) where
  h : F
  l : F
  m : F
  u : F
  w : F
  a : V F
  b : V F

def cubeTuple (F : Type) : CubeKey F ≃ F × F × F × F × F × V F × V F where
  toFun i := (i.h,i.l,i.m,i.u,i.w,i.a,i.b)
  invFun := fun ⟨h,l,m,u,w,a,b⟩ => ⟨h,l,m,u,w,a,b⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (F : Type) [Finite F] : Finite (CubeKey F) := Finite.of_equiv _ (cubeTuple F).symm

variable {p : ℕ}
local notation "K" => ZMod p

theorem cubeKeyCard : Nat.card (CubeKey K) = p^9 := by
  rw [Nat.card_congr (cubeTuple K)]
  simp only [V,Nat.card_prod,Nat.card_zmod]
  ring

variable [Fact p.Prime]

def cubeOff (v h l m u : K) (a b : V K) :=
  h*b.2^2/2+l*b.1+m*b.2+u+v*spill b.2 a.2

def cubeJoin (v : K) (i j : CubeKey K) : CubeKey K :=
  ⟨i.h+j.h,i.l+j.l,i.m+j.m+i.l*j.h,
   j.u+cubeOff v i.h i.l (i.m+i.a.1) i.u i.a j.a,
   j.w+cubeOff v i.h (i.l+i.b.2) (i.m+i.b.2*i.h) i.w i.b j.b,
   loc i.h i.a j.a,loc i.h i.b j.b⟩

def cubeId (F : Type) [Zero F] : CubeKey F := ⟨0,0,0,0,0,0,0⟩

def cubeRow (v : K) (i : CubeKey K) := cubeStep v i.h i.l (i.m+i.a.1) i.u i.a
def cubeCol (v : K) (i : CubeKey K) := cubeStep v i.h (i.l+i.b.2) (i.m+i.b.2*i.h) i.w i.b

theorem cubeStepJoin (hp : 5 ≤ p) (v h l m u k r n w : K) (a b : V K) (x : Point K) :
    cubeStep v h l m u a (cubeStep v k r n w b x) =
    cubeStep v (h+k) (l+r) (m+n+l*k+h*b.2) (w+cubeOff v h l m u a b) (loc h a b) x := by
  have hn := twoUnit (p:=p) (by omega)
  refine Prod.ext (loc_join h k x.1 a b).symm ?_
  simp [cubeStep,cubeOff,loc,skew]
  field_simp
  linear_combination 2*v * cubeCarryCocycle x.1.2 b.2 a.2

theorem cubeRowJoin (hp : 5 ≤ p) (v : K) (i j : CubeKey K) (x : Point K) :
    cubeRow v (cubeJoin v i j) x = cubeRow v i (cubeRow v j x) := by
  unfold cubeRow
  rw [cubeStepJoin hp]
  simp only [cubeJoin]
  congr 1
  simp [loc,skew]
  ring

theorem cubeColJoin (hp : 5 ≤ p) (v : K) (i j : CubeKey K) (x : Point K) :
    cubeCol v (cubeJoin v i j) x = cubeCol v i (cubeCol v j x) := by
  unfold cubeCol
  rw [cubeStepJoin hp]
  simp only [cubeJoin]
  congr 1 <;> simp [loc,skew] <;> ring

theorem cubeJoinLeft (v : K) (i : CubeKey K) : Injective (cubeJoin v i) := by
  rintro ⟨h,l,m,u,w,a,b⟩ ⟨j,k,n,r,s,c,d⟩ e
  simp only [cubeJoin,CubeKey.mk.injEq,add_right_inj] at e
  obtain ⟨eh,el,em,eu,ew,ea,eb⟩ := e
  obtain rfl : a = c := (loc_bij _ _).injective ea
  obtain rfl : b = d := (loc_bij _ _).injective eb
  subst j k
  simp only [add_left_inj,add_right_inj] at em eu ew
  rw [em,eu,ew]

theorem cubeJoinRight (v : K) (i : CubeKey K) : Injective (fun j => cubeJoin v j i) := by
  rintro ⟨h,l,m,u,w,a,b⟩ ⟨j,k,n,r,s,c,d⟩ e
  simp only [cubeJoin,CubeKey.mk.injEq,add_left_inj,add_right_inj] at e
  obtain ⟨eh,el,em,eu,ew,ea,eb⟩ := e
  subst j k
  simp only [loc,add_right_inj] at ea eb
  subst c d
  simp only [add_left_inj] at em
  subst n
  simp only [cubeOff,add_left_inj,add_right_inj] at eu ew
  rw [eu,ew]

end
end GraphMatroidUltimate

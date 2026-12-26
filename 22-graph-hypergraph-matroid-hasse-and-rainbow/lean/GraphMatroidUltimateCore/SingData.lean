import GraphMatroidUltimateCore.FlatGroup

namespace GraphMatroidUltimate
open GraphMatroidFrontier Function
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

structure Vertical (F : Type) where
  d : F
  u : F
  w : F
  g : F
  b : F
  s : F
  U : F
  W : F

namespace Vertical
variable (D : Vertical (ZMod p))

def small : CubeKey K := ⟨0,0,D.d,D.u,D.w,(1,0),(D.d,0)⟩
def large : CubeKey K := ⟨1,0,D.s,D.U,D.W,(0,0),(D.g,D.b)⟩
def Valid := D.d ≠ 0 ∧ 1+D.d ≠ 0 ∧ D.b ≠ 0
def Holds (f : FlatMap p) := flatStable f D.small ∧ flatStable f D.large

def move (e : K → K) (x : Point K) : Point K :=
  ((x.1.1+(1+D.d)*e x.1.2,x.1.2),
   x.2+(D.w+(1+D.d)*x.1.2+D.u)*e x.1.2)

def via (e : K → K) (x : Point K) : Point K :=
  ((x.1.1+D.d*e x.1.2,x.1.2),x.2+D.w*e x.1.2)

theorem moveAdd (a b : K → K) (x : Point K) :
    D.move a (D.move b x) = D.move (a+b) x := by
  simp [move,Prod.ext_iff]
  split_ands <;> ring

theorem moveInj (a : K → K) : Injective (D.move a) := by
  intro x y h
  have e := congrArg (D.move (-a)) h
  simpa [moveAdd,show ∀ z : Point K, D.move 0 z = z from fun z => by simp [move]] using e

theorem viaInj (a : K → K) : Injective (D.via a) := by
  intro x y h
  have e := congrArg (D.via (-a)) h
  simpa [via,add_assoc] using e

theorem along (f : FlatMap p) (hf : D.Holds f) (x : Point K) (t : K) :
    f.val ((x.1.1+t,x.1.2), x.2+((1+D.d)*x.1.2+D.u)*t) =
      (( (f.val x).1.1+D.d*t,(f.val x).1.2),
      (f.val x).2+(D.d*(f.val x).1.2+D.w)*t) := by
  let r (t : K) : Point K := ((x.1.1+t,x.1.2), x.2+((1+D.d)*x.1.2+D.u)*t)
  let c (t : K) : Point K := (((f.val x).1.1+D.d*t,(f.val x).1.2),
      (f.val x).2+(D.d*(f.val x).1.2+D.w)*t)
  have h (n : ℕ) : f.val (r n) = c n := by
    induction n with
    | zero => simp [r,c]
    | succ n ih =>
      have a : r (↑(n+1 : ℕ)) = cubeRow 0 D.small (r n) := by
        simp [r,cubeRow,small,cubeStep,loc,skew,Prod.ext_iff]
        split_ands <;> ring
      have b : c (↑(n+1 : ℕ)) = cubeCol 0 D.small (c n) := by
        simp [c,cubeCol,small,cubeStep,loc,skew,Prod.ext_iff]
        split_ands <;> ring
      rw [a,hf.1,ih,b]
  simpa only [ZMod.natCast_zmod_val] using h t.val

theorem compatible (f : FlatMap p) (hf : D.Holds f) (e : K → K) (x : Point K) :
    op (factor 0 0) x (f.val (D.move e x)) =
    op (factor 0 0) (D.via e x) (f.val (D.via e x)) := by
  have a := D.along f hf (D.via e x) (e x.1.2)
  rw [show (((D.via e x).1.1+e x.1.2,(D.via e x).1.2),
      (D.via e x).2+((1+D.d)*(D.via e x).1.2+D.u)*e x.1.2) = D.move e x by
    simp [move,via,Prod.ext_iff]; split_ands <;> ring] at a
  rw [a]
  simp [via,op,factor,Prod.ext_iff]
  split_ands <;> ring

def turn (f : FlatMap p) (hf : D.Holds f) (e : K → K) : FlatMap p :=
  ⟨f.val ∘ D.move e,f.property.1.comp (D.moveInj e),by
    intro x y h
    exact D.viaInj e (f.property.2 ((D.compatible f hf e x).symm.trans
      (h.trans (D.compatible f hf e y))))⟩

theorem turn_holds (f : FlatMap p) (hf : D.Holds f) (e : K → K) :
    D.Holds (D.turn f hf e) := by
  constructor
  · intro x
    change f.val (D.move e _) = cubeCol _ _ (f.val (D.move e x))
    rw [← hf.1]
    apply congrArg f.val
    simp [small,cubeRow,cubeStep,loc,skew,move,Prod.ext_iff]
    split_ands <;> ring
  · intro x
    change f.val (D.move e _) = cubeCol _ _ (f.val (D.move e x))
    rw [← hf.2]
    apply congrArg f.val
    simp [large,cubeRow,cubeStep,loc,skew,move,Prod.ext_iff]
    split_ands <;> ring

end Vertical
end
end GraphMatroidUltimate

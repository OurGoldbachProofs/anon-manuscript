import GraphMatroidUltimateCore.SingCount

namespace GraphMatroidUltimate
open GraphMatroidFrontier Function
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

def reversePoint (x : Point K) : Point K := (-x.1,-x.2+x.1.1*x.1.2)

theorem reverseTwice (x : Point K) : reversePoint (reversePoint x) = x := by
  simp [reversePoint]

theorem reverseCell (x y : Point K) :
    op (factor 0 0) (reversePoint y) (reversePoint x) =
    reversePoint (op (factor 0 0) x y) := by
  simp [reversePoint,op,factor,Prod.ext_iff]
  ring

theorem reverseLast (x y : Point K) :
    op (factor 0 0) (op (factor 0 0) x y) (reversePoint y) = x := by
  simp [reversePoint,op,factor,Prod.ext_iff]
  ring

def switchBase (b : Bool) (f : FlatMap p) (x : Point K) : Point K :=
  if b then op (factor 0 0) x (f.val x) else reversePoint (f.val x)

def switchNext (b : Bool) (f : FlatMap p) (x : Point K) : Point K :=
  if b then reversePoint (f.val x) else reversePoint x

theorem switchInj (b : Bool) (f : FlatMap p) : Bijective (switchBase b f) := by
  cases b
  · exact Finite.injective_iff_bijective.mp
      ((show Involutive (reversePoint (p:=p)) from reverseTwice).injective.comp f.property.1)
  · exact Finite.injective_iff_bijective.mp f.property.2

def switchMap (b : Bool) (f : FlatMap p) : FlatMap p := by
  let E := Equiv.ofBijective _ (switchInj b f)
  let g := switchNext b f ∘ E.symm
  have inj := (show Involutive (reversePoint (p:=p)) from reverseTwice).injective
  refine ⟨g,?_,?_⟩
  · cases b
    · exact inj.comp E.symm.injective
    · exact (inj.comp f.property.1).comp E.symm.injective
  · intro v w e
    obtain ⟨x,rfl⟩ := E.surjective v
    obtain ⟨y,rfl⟩ := E.surjective w
    simp only [g, comp_apply,E.symm_apply_apply] at e
    change op _ (switchBase b f x) (switchNext b f x) =
      op _ (switchBase b f y) (switchNext b f y) at e
    apply congrArg E
    cases b
    · exact f.property.2 (inj (by simpa [switchBase,switchNext,reverseCell] using e))
    · simpa [switchBase,switchNext,reverseLast] using e

theorem switchEval (b : Bool) (f : FlatMap p) (x : Point K) :
    (switchMap b f).val (switchBase b f x) = switchNext b f x := by
  let E := Equiv.ofBijective _ (switchInj b f)
  exact congrArg (switchNext b f) (E.symm_apply_apply x)

theorem switchTwice (b : Bool) (f : FlatMap p) :
    switchMap b (switchMap b f) = f := by
  refine Subtype.ext (funext fun x => ?_)
  have h := switchEval b (switchMap b f) (switchBase b f x)
  have e := switchEval b f x
  cases b
  · simp only [switchBase,switchNext,Bool.false_eq_true,↓reduceIte] at e h
    rw [e,reverseTwice,reverseTwice] at h
    exact h
  · simp only [switchBase,switchNext,↓reduceIte] at e h
    rw [e,reverseTwice,reverseLast] at h
    exact h

def switchKey (b : Bool) (i : CubeKey K) : CubeKey K :=
  if b then ⟨i.h,i.l+i.b.2,i.m+i.b.2*i.h-i.b.1,i.u+i.w+i.a.1*i.b.2,
     -i.w+i.b.1*i.b.2,i.a+i.b,-i.b⟩
  else ⟨i.h,i.l,i.m,-i.w+i.b.1*i.b.2,-i.u+i.a.1*i.a.2,-i.b,-i.a⟩

theorem switchStable (hp : 5 ≤ p) (b : Bool) (f : FlatMap p) (i : CubeKey K)
    (hi : flatStable f i) : flatStable (switchMap b f) (switchKey b i) := by
  have hn := twoUnit (p:=p) (by omega)
  unfold flatStable at hi
  intro v
  obtain ⟨x,rfl⟩ := (switchInj b f).surjective v
  have R : cubeRow 0 (switchKey b i) (switchBase b f x) =
      switchBase b f (cubeRow 0 i x) := by
    cases b <;> simp [switchKey,switchBase,hi]
    · simp [cubeRow,cubeCol,cubeStep,reversePoint,loc,skew,Prod.ext_iff]
      split_ands <;> field_simp <;> ring
    · unfold cubeRow cubeCol
      rw [cubeProduct hp]
      simp [cubeStep]
  rw [R,switchEval,switchEval]
  cases b <;> simp [switchKey,switchNext,hi]
  all_goals
    simp [cubeRow,cubeCol,cubeStep,reversePoint,loc,skew,Prod.ext_iff]
    split_ands <;> field_simp <;> ring

end
end GraphMatroidUltimate

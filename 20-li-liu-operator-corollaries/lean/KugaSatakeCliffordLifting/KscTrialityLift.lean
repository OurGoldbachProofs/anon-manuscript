import KugaSatakeCliffordLifting.KscBlockEquivalence

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace KugaSatakeCliffordLifting

open CliffordAlgebra
variable {K : Type*} [Field K] {d : K}

def diagonalAction (t : Triples K) (s : DoubleOct K) : DoubleOct K :=
  (t.2.1 s.1,t.2.2 s.2)

theorem totalExt (hd : d ≠ 0) {s t : DoubleOct K}
    (e : ∀ r, totalB d s r = totalB d t r) : s = t := by
  apply Prod.ext
  · exact octExt hd fun y => by simpa [totalB] using e (y,0)
  · exact octExt hd fun y => by simpa [totalB] using e (0,y)

theorem totalSymm (s t : DoubleOct K) : totalB d s t = totalB d t s := by
  change octB d s.1 t.1 + octB d s.2 t.2 = octB d t.1 s.1 + octB d t.2 s.2
  rw [octSymm d s.1,octSymm d s.2]

theorem scalarTensor (x y z : Oct K) :
    totalB d (gamma d x (y,0)) (0,z) = trilinear d x y z := by
  change octB d (para d 0 x) 0 + octB d (para d x y) z = _
  rw [map_zero,zero_add,tensorB]

variable [CharZero K]

theorem normToB (f : Oct K ≃ₗ[K] Oct K) (h : ∀ x, octNorm d (f x) = octNorm d x)
    (x y : Oct K) : octB d (f x) (f y) = octB d x y := by
  have e (z) : octB d (f z) (f z) = octB d z z := h z
  have t := e (x+y)
  simp only [map_add, LinearMap.add_apply,e] at t
  rw [octSymm d y x, octSymm d (f y) (f x)] at t
  exact mul_left_cancel₀ (by norm_num : (2:K) ≠ 0) (by linear_combination t)

theorem paraCovariant (hd : d ≠ 0) (g : related d) (x y : Oct K) :
    para d (g.val.1 x) (g.val.2.1 y) = g.val.2.2 (para d x y) := by
  apply octExt hd
  intro z
  obtain ⟨w,rfl⟩ := g.val.2.2.surjective z
  rw [tensorB, g.property.2.2.2, normToB _ g.property.2.2.1, tensorB]

theorem gammaCovariant (hd : d ≠ 0) (g : related d) (x : Oct K) (s : DoubleOct K) :
    gamma d (g.val.1 x) (diagonalAction g.val s) = diagonalAction g.val (gamma d x s) :=
  Prod.ext (paraCovariant hd (cycle (cycle g)) s.2 x) (paraCovariant hd g x s.1)

def spinLift (hd : d ≠ 0) (t : Triples K) : even (octForm d) :=
  (halfSpinIsomorphism hd).symm (t.2.1.toLinearMap,t.2.2.toLinearMap)

theorem liftAction (hd : d ≠ 0) (t : Triples K) (s : DoubleOct K) :
    cliffAction d (spinLift hd t).val s = diagonalAction t s := by
  have e : onBlocks d (spinLift hd t) = (t.2.1.toLinearMap,t.2.2.toLinearMap) :=
    (halfSpinIsomorphism hd).apply_symm_apply _
  obtain ⟨u,v⟩ := s
  rw [twoHalves,e]
  rfl

theorem liftIsometry (hd : d ≠ 0) (g : related d) (s t : DoubleOct K) :
    totalB d (cliffAction d (spinLift hd g.val).val s) (cliffAction d (spinLift hd g.val).val t) =
      totalB d s t := by
  rw [liftAction,liftAction]
  exact congrArg₂ (· + ·) (normToB _ g.property.2.1 s.1 t.1)
    (normToB _ g.property.2.2.1 s.2 t.2)

theorem liftNorm (hd : d ≠ 0) (g : related d) :
    normElement (spinLift hd g.val).val = 1 := by
  apply (gammaBijective hd).1
  apply LinearMap.ext
  intro s
  apply totalExt hd
  intro t
  rw [normElement,map_mul,mul_apply_eq_comp,actionAdjoint,reverse_reverse,
    liftIsometry,map_one,one_apply_eq_self]

theorem liftNormalizes (hd : d ≠ 0) (g : related d) (x : Oct K) :
    ι (octForm d) (g.val.1 x) * (spinLift hd g.val).val = (spinLift hd g.val).val * ι (octForm d) x := by
  apply (gammaBijective hd).1
  apply LinearMap.ext
  intro s
  rw [map_mul,map_mul,gammaVector,gammaVector,mul_apply_eq_comp,mul_apply_eq_comp,
    liftAction,liftAction,gammaCovariant hd]

theorem normalizerCriterion (hd : d ≠ 0) (t : Triples K) :
    t ∈ related d ↔ (∀ v, octNorm d (t.1 v) = octNorm d v) ∧
      normElement (spinLift hd t).val = 1 ∧
      ∀ x, ι (octForm d) (t.1 x) * (spinLift hd t).val = (spinLift hd t).val * ι (octForm d) x := by
  constructor
  · intro ht
    exact ⟨ht.1,liftNorm hd ⟨t,ht⟩,liftNormalizes hd ⟨t,ht⟩⟩
  rintro ⟨hv,hn,he⟩
  have isom (s r : DoubleOct K) : totalB d (diagonalAction t s) (diagonalAction t r) = totalB d s r := by
    unfold normElement at hn
    rw [← liftAction hd,← liftAction hd,actionAdjoint,← mul_apply_eq_comp,← map_mul,hn,
      map_one,one_apply_eq_self]
  refine ⟨hv,fun y => ?_,fun z => ?_,fun x y z => ?_⟩
  · change octB d (t.2.1 y) (t.2.1 y) = octB d y y
    simpa [diagonalAction,totalB] using isom (y,0) (y,0)
  · change octB d (t.2.2 z) (t.2.2 z) = octB d z z
    simpa [diagonalAction,totalB] using isom (0,z) (0,z)
  · have hh := congrArg (fun a => cliffAction d a (y,0)) (he x)
    simp only [map_mul,mul_apply_eq_comp,gammaVector,liftAction] at hh
    have eq := isom (gamma d x (y,0)) (0,z)
    rw [← hh] at eq
    simpa only [diagonalAction,map_zero,scalarTensor] using eq

end KugaSatakeCliffordLifting

import TwistCompatibility.Genus2.Local.StarGraph

noncomputable section
namespace TwistCompatibility.Genus2.Local.Star

open Module LinearMap Family Matrix
local notation "𝔹" => ZMod 2

theorem row_sum {c : RootData} {ε : 𝔹} (hc : reversed c ε) (a : 𝔹) (i : Fin 6) :
    ∑ j, rootMatrix c a i j = a + ε := by
  have h := congrArg (fun M : RootData => ∑ j, M i j) (transpose_sum hc a)
  simp [Finset.sum_add_distrib,column_sum,ones,Matrix.one_apply,mul_add,nsmul_eq_mul] at h
  grind

theorem normalize_action {c : RootData} {ε : 𝔹} (hc : reversed c ε) (a : 𝔹)
    (x : EvenWords) (i : Fin 6) :
    (onEven c a (canon (cut x))).val i = (onEven c a x).val i + (a+ε) * x.val 5 := by
  change (∑ j, rootMatrix c a i j * binary (cut x) j) =
    (∑ j, rootMatrix c a i j * x.val j) + _
  simp only [normalize,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,row_sum hc]

/-- The sum of branch columns is independent of the constant representative. -/
theorem root_quotient {c : RootData} {ε : 𝔹} (hc : reversed c ε) (a : 𝔹)
    (x : EvenWords) : rootMap c a (cut x) = cut (onEven c a x) := by
  rw [rootMap_apply]
  funext i
  change (onEven c a (canon (cut x))).val (i.castAdd 2) +
    (onEven c a (canon (cut x))).val 5 =
    (onEven c a x).val (i.castAdd 2) + (onEven c a x).val 5
  rw [normalize_action hc,normalize_action hc]
  grind

def twoLeaves (i j : Fin 6) : EvenWords :=
  ⟨Pi.single i 1 + Pi.single j 1, by
    rw [mem_ker]
    change (∑ k, (Pi.single i 1 + Pi.single j 1 : Word) k) = 0
    simp [Finset.sum_add_distrib,CharTwo.add_self_eq_zero]⟩

theorem branch_classes {c : RootData} {ε : 𝔹} (hc : reversed c ε) (a : 𝔹)
    (i j k : Fin 6) :
    binary (rootMap c a (cut (twoLeaves i j))) k =
      (rootMatrix c a k i + rootMatrix c a k j) +
      (rootMatrix c a 5 i + rootMatrix c a 5 j) := by
  rw [root_quotient hc,normalize,onEven_apply]
  simp [twoLeaves,Matrix.mulVec_add]

/-- The missing sixth leaf of the quintic is the pole. For a finite column
its difference to infinity is normalized to zero. -/
def quintic (c : RootData) : Prop := ∀ i, i ≠ 5 → c 5 i = 0

theorem pole_column {c : RootData} {ε : 𝔹} (hc : reversed c ε) (hp : quintic c)
    (a : 𝔹) : rootMatrix c a 5 5 = a + ε := by
  have h : (∑ j, rootMatrix c a 5 j) = rootMatrix c a 5 5 := by
    apply Finset.sum_eq_single 5
    · intro j _ hj
      rw [root_offdiag c a (Ne.symm hj),hp j hj]
    · simp
  exact h.symm.trans (row_sum hc a 5)

theorem quintic_offdiag {c : RootData} {ε : 𝔹} (hc : reversed c ε) (hp : quintic c)
    (a : 𝔹) {i j : Fin 6} (hi : i ≠ 5) (hj : j ≠ 5) (hij : i ≠ j) :
    binary (rootMap c a (cut (twoLeaves j 5))) i = a + c i j := by
  have he := hc _ _ hi
  rw [hp i hi,add_zero] at he
  rw [branch_classes hc,root_offdiag _ _ hij,root_offdiag _ _ hi,root_offdiag _ _ (Ne.symm hj),
    pole_column hc hp,hp j hj,he]
  grind

theorem quintic_diag {c : RootData} {ε : 𝔹} (hc : reversed c ε) (hp : quintic c)
    (a : 𝔹) {j : Fin 6} (hj : j ≠ 5) :
    binary (rootMap c a (cut (twoLeaves j 5))) j =
      ∑ i : Fin 6, if i = j ∨ i = 5 then 0 else a + c i j := by
  let x := rootMap c a (cut (twoLeaves j 5))
  have h : ∑ i, binary x i = 0 := even_binary x
  have hx : ∀ i, binary x i = (if i = j then binary x j else 0) +
      (if i = j ∨ i = 5 then 0 else a + c i j) := by
    intro i
    by_cases hij : i = j
    · simp [hij]
    by_cases hi : i = 5
    · subst i
      simp [Ne.symm hj,binary]
    simp [hi,hij,x,quintic_offdiag hc hp _ hi hj hij]
  conv_lhs at h => arg 2; ext i; rw [hx i]
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
  exact CharTwo.add_eq_zero.mp h

end TwistCompatibility.Genus2.Local.Star

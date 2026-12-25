import TwistCompatibility.Genus2.Local.StarRoots

noncomputable section
namespace TwistCompatibility.Genus2.Local.Star

open Module LinearMap Family Matrix
local notation "𝔹" => ZMod 2

def left : Fin 3 → Fin 6 := ![0,2,4]
def right : Fin 3 → Fin 6 := ![1,3,5]

theorem left_ne_right (i : Fin 3) : left i ≠ right i := by fin_cases i <;> decide

def pairWord (i : Fin 3) : EvenWords :=
  ⟨Pi.single (left i) 1 + Pi.single (right i) 1, by
    rw [mem_ker]
    change (∑ j, (Pi.single (left i) 1 + Pi.single (right i) 1 : Word) j) = 0
    simp [Finset.sum_add_distrib,CharTwo.add_self_eq_zero]⟩

theorem cut_pair (i : Fin 3) : cut (pairWord i) = b i := by
  funext j
  fin_cases i <;> fin_cases j <;> rfl

theorem pair_test (i : Fin 3) (x : EvenWords) :
    weil (b i) (cut x) = x.val (left i) + x.val (right i) := by
  rw [← cut_pair,weil_quotient]
  simp [pairWord,add_dotProduct]

/-- From outside the pair the two root differences have the same unit bit. -/
def collision (c : RootData) (i : Fin 3) : Prop :=
  ∀ k, k ≠ left i → k ≠ right i → c k (left i) = c k (right i)

def outside (c : RootData) (i : Fin 3) (j : Fin 6) : 𝔹 :=
  ∑ k, if k = left i ∨ k = right i then 0 else c k j

def splitting (c : RootData) (a : 𝔹) : Bits := fun i => a + outside c i (left i)

theorem outside_agree {c : RootData} {i : Fin 3} (h : collision c i) :
    outside c i (left i) = outside c i (right i) := by
  apply Finset.sum_congr rfl
  intro k _
  by_cases hl : k = left i
  · simp [hl]
  by_cases hr : k = right i
  · simp [hr]
  simp [hl,hr,h k hl hr]

theorem outside_rows {c : RootData} {ε : 𝔹} {i : Fin 3} (hc : reversed c ε)
    (h : collision c i) (k : Fin 6) (hl : k ≠ left i) (hr : k ≠ right i) :
    c (left i) k = c (right i) k := by
  have h₁ := hc _ _ hl
  rw [h k hl hr] at h₁
  exact add_left_cancel (h₁.trans (hc _ _ hr).symm)

theorem endpoint_sum (c : RootData) (a : 𝔹) (i : Fin 3) (j : Fin 6)
    (hj : j = left i ∨ j = right i) :
    rootMatrix c a (left i) j + rootMatrix c a (right i) j = a + outside c i j := by
  let M := rootMatrix c a
  have h : ∑ k, M k j = M (left i) j + M (right i) j + outside c i j := by
    calc
      _ = ∑ k, ((if k = left i then M k j else 0) + (if k = right i then M k j else 0)
          + (if k = left i ∨ k = right i then 0 else c k j)) := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hl : k = left i
        · simp [hl,left_ne_right]
        by_cases hr : k = right i
        · simp [hr,Ne.symm (left_ne_right i)]
        have hn : k ≠ j := by rcases hj with rfl|rfl <;> assumption
        simp [hl,hr,M,root_offdiag _ _ hn]
      _ = _ := by simp [Finset.sum_add_distrib,outside]
  rw [column_sum] at h
  change M (left i) j + M (right i) j = _
  rw [h,add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem root_pair_row {c : RootData} {ε : 𝔹} {i : Fin 3} (hc : reversed c ε)
    (h : collision c i) (a : 𝔹) (k : Fin 6) :
    rootMatrix c a (left i) k + rootMatrix c a (right i) k =
      (if k = left i then splitting c a i else 0) +
      (if k = right i then splitting c a i else 0) := by
  by_cases hl : k = left i
  · subst k
    simp [endpoint_sum c a i _ (Or.inl rfl),splitting,left_ne_right]
  by_cases hr : k = right i
  · subst k
    simp [endpoint_sum c a i _ (Or.inr rfl),splitting,Ne.symm (left_ne_right i),outside_agree h]
  simp [hl,hr,root_offdiag _ _ (Ne.symm hl),root_offdiag _ _ (Ne.symm hr),
    outside_rows hc h k hl hr,CharTwo.add_self_eq_zero]

theorem pair_character {c : RootData} {ε : 𝔹} {i : Fin 3} (hc : reversed c ε)
    (h : collision c i) (a : 𝔹) (x : V) :
    weil (b i) (rootMap c a x) = splitting c a i * weil (b i) x := by
  rw [rootMap_apply,pair_test,onEven_apply]
  change (∑ k, rootMatrix c a (left i) k * (canon x).val k) +
    (∑ k, rootMatrix c a (right i) k * (canon x).val k) = _
  rw [← Finset.sum_add_distrib]
  simp_rw [← add_mul,root_pair_row hc h]
  have hpair := pair_test i (canon x)
  rw [cut_canon] at hpair
  simp [add_mul,ite_mul,Finset.sum_add_distrib,hpair,mul_add]

theorem paired_cross {c : RootData} {ε : 𝔹} {d : Bits} (hc : reversed c ε)
    (h : ∀ i, d i ≠ 0 → collision c i) (a : 𝔹) (x y : V) :
    weil (N d x) (rootMap c a y) = weil (rootMap c a x) (N d y) := by
  rw [weil_symm (rootMap c a x),N_combine,N_combine,combine_pairing,combine_pairing]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : d i = 0
  · simp [hi]
  rw [pair_character hc (h i hi),pair_character hc (h i hi)]
  ring

theorem three_outside_cancel {c : RootData} {ε : 𝔹} (hc : reversed c ε)
    (h : ∀ i, collision c i) (a : 𝔹) (i : Fin 3) : splitting c a i = a := by
  have he (j : Fin 3) : (if left j = left i ∨ left j = right i then 0 else c (left j) (left i)) +
      (if right j = left i ∨ right j = right i then 0 else c (right j) (left i)) = 0 := by
    by_cases hij : i = j
    · subst i
      simp
    have hl : left i ≠ left j := by
      revert hij
      fin_cases i <;> fin_cases j <;> decide
    have hr : left i ≠ right j := by fin_cases i <;> fin_cases j <;> decide
    have hl' : left j ≠ right i := by fin_cases i <;> fin_cases j <;> decide
    have hr' : right j ≠ right i := by
      revert hij
      fin_cases i <;> fin_cases j <;> decide
    simp [Ne.symm hl,Ne.symm hr,hl',hr',outside_rows hc (h j) _ hl hr,CharTwo.add_self_eq_zero]
  have h₀ := he 0
  have h₁ := he 1
  have h₂ := he 2
  simp only [splitting,outside,Fin.sum_univ_succ,Finset.univ_eq_empty,
    Finset.sum_empty,add_zero]
  apply add_eq_left.mpr
  simpa only [add_assoc,add_zero] using!
    congrArg₂ (· + ·) h₀ (congrArg₂ (· + ·) h₁ h₂)

end TwistCompatibility.Genus2.Local.Star

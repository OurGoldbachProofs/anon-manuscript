module

public import EffectiveMordellLangAndChabauty.ConePacking
public import EffectiveMordellLangAndChabauty.ConeRepulsion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellLangAndChabauty

variable {G : Type*} [AddCommGroup G] {g r : ℕ} {v : G →+ RankSpace r}
  {S : Set G} {C L T : ℝ} {a : ℚ} {frame : ℝ} {B : ℕ}

lemma mumfordShellCount (diag : MumfordDiagonal v S g C L) (ht : 0 < T)
    (hc : 16 * C ≤ T) (hl : (16 * L) ^ 2 ≤ T)
    (U : Finset G) (sub : (U : Set G) ⊆ S)
    (range : ∀ P ∈ U, T ≤ ntSquare v P ∧ ntSquare v P ≤ 4 * T) :
    U.card ≤ 5 ^ r := by
  apply sphericalCode U (fun P => rayUnit (v P))
  · intro P hp
    exact rayUnitNorm (lt_of_le_of_ne (norm_nonneg _)
      (sq_pos_iff.mp (ht.trans_le (range P hp).1)).symm)
  intro P hp Q hq hne
  rcases le_total (ntSquare v P) (ntSquare v Q) with h | h
  · exact shellSeparation diag ht hc hl (sub hp) (sub hq) hne (range P hp).1 h (range Q hq).2
  rw [dist_comm]
  exact shellSeparation diag ht hc hl (sub hq) (sub hp) hne.symm (range Q hq).1 h (range P hp).2

/-- Exactly N shells suffice from T to 4^N T. The bottom endpoint is
charged to the small points and the top endpoint is included. -/
theorem mumfordFiniteCount (diag : MumfordDiagonal v S g C L)
    (small : UniformLangHeight (ntSquare v) a frame B) (ht : 0 < T)
    (hc : 16 * C ≤ T) (hl : (16 * L) ^ 2 ≤ T) {m : ℕ}
    (hm : T ≤ (m : ℝ) ^ 2 * ((a : ℝ) * frame))
    (N : ℕ) (U : Finset G) (sub : (U : Set G) ⊆ S)
    (high : ∀ P ∈ U, ntSquare v P ≤ 4 ^ N * T) :
    U.card ≤ B * (2 * m + 1) ^ r + N * 5 ^ r := by
  classical
  induction N generalizing U with
  | zero =>
    simp only [pow_zero, one_mul] at high
    simpa using enlargeSmallCount small U (m := m) (fun P hp => (high P hp).trans hm)
  | succ N ih =>
    let J := 4 ^ N * T
    have tj : T ≤ J := le_mul_of_one_le_left ht.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4))
    let A := fun P => ntSquare v P ≤ J
    have h₁ := ih (U.filter A) ((Finset.coe_subset.mpr (Finset.filter_subset _ _)).trans sub)
      (fun P hp => (Finset.mem_filter.mp hp).2)
    have h₂ := mumfordShellCount diag (ht.trans_le tj) (hc.trans tj) (hl.trans tj)
      (U.filter fun P => ¬A P) ((Finset.coe_subset.mpr (Finset.filter_subset _ _)).trans sub)
      (fun P hp => by
        obtain ⟨hp', hn⟩ := Finset.mem_filter.mp hp
        refine ⟨(lt_of_not_ge hn).le, ?_⟩
        simpa only [J, pow_succ', mul_assoc] using high P hp')
    rw [Nat.succ_mul N, ← Nat.add_assoc, ← Finset.card_filter_add_card_filter_not (s := U) A]
    exact Nat.add_le_add h₁ h₂

lemma boundedSectionsFinite {X : Type*} {A : Set X} {b : ℕ}
    (bound : ∀ U : Finset X, (U : Set X) ⊆ A → U.card ≤ b) :
    A.Finite ∧ A.ncard ≤ b := by
  have finite : A.Finite := by
    by_contra hinf
    obtain ⟨U, sub, hc⟩ := Set.Infinite.exists_subset_card_eq hinf (b + 1)
    have := bound U sub
    omega
  refine ⟨finite, ?_⟩
  rw [Set.ncard_eq_toFinset_card A finite]
  exact bound _ (by simp)

lemma ntTorsionZero {P : G} (torsion : IsOfFinAddOrder P) (v : G →+ RankSpace r) :
    ntSquare v P = 0 := by
  obtain ⟨n, hn, h⟩ := torsion.exists_nsmul_eq_zero
  have hv := congrArg v h
  rw [map_nsmul, map_zero, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_zero] at hv
  have hzero := hv.resolve_left (by exact_mod_cast hn.ne')
  simp [ntSquare, hzero]

/-- A common bound for the kernel of the metric quotient. -/
lemma zeroHeightCount (small : UniformLangHeight (ntSquare v) a frame B)
    (zero : ∀ P ∈ S, ntSquare v P = 0) :
    S.Finite ∧ S.ncard ≤ B := by
  apply boundedSectionsFinite
  intro U sub
  apply small.count
  intro P hP
  rw [zero P (sub hP)]
  exact mul_nonneg (by exact_mod_cast small.fraction.le) small.scale.le

theorem subgroupTorsionCount (small : UniformLangHeight (ntSquare v) a frame B) :
    {P : G | IsOfFinAddOrder P}.Finite ∧ {P : G | IsOfFinAddOrder P}.ncard ≤ B :=
  zeroHeightCount small fun _ ht => ntTorsionZero ht v

theorem rankZeroCount {w : G →+ RankSpace 0}
    (small : UniformLangHeight (ntSquare w) a frame B) (A : Set G) :
    A.Finite ∧ A.ncard ≤ B := by
  apply zeroHeightCount small
  intro P _
  have h : w P = 0 := Subsingleton.elim _ _
  simp [ntSquare, h]

variable {k disc truncated big : G → ℝ} {ε : ℚ} {K A D H : ℝ}

theorem canonicalCeiling (data : TruncatedHeight (ntSquare v) S k disc truncated big ε K A D H)
    {P : G} (hp : P ∈ S) : ntSquare v P ≤ max (A * K + D) H := by
  by_cases he : P ∈ data.exceptions
  · exact (data.exceptional P hp he).trans (le_max_right _ _)
  apply le_max_of_le_left
  apply (data.comparison P hp he).trans
  exact add_le_add_left (mul_le_mul_of_nonneg_left (by linarith only [data.estimate P hp he])
    data.multiplier) _

/-- Effective count for the full intersection S, with no rank restriction.
The natural numbers m and N are upper witnesses, so rational enclosures
of all metric constants suffice. -/
theorem effectiveMordellLang (diag : MumfordDiagonal v S g C L)
    (small : UniformLangHeight (ntSquare v) a frame B)
    (data : TruncatedHeight (ntSquare v) S k disc truncated big ε K A D H)
    (ht : 0 < T) (hc : 16 * C ≤ T) (hl : (16 * L) ^ 2 ≤ T) {m N : ℕ}
    (hm : T ≤ (m : ℝ) ^ 2 * ((a : ℝ) * frame))
    (hn : max (A * K + D) H ≤ 4 ^ N * T) :
    S.Finite ∧ S.ncard ≤ B * (2 * m + 1) ^ r + N * 5 ^ r := by
  apply boundedSectionsFinite
  intro U sub
  exact mumfordFiniteCount diag small ht hc hl hm N U sub
    fun _ hp => (canonicalCeiling data (sub hp)).trans hn


#print axioms mumfordShellCount
#print axioms mumfordFiniteCount
#print axioms boundedSectionsFinite
#print axioms ntTorsionZero
#print axioms zeroHeightCount
#print axioms subgroupTorsionCount
#print axioms rankZeroCount
#print axioms canonicalCeiling
#print axioms effectiveMordellLang

end EffectiveMordellLangAndChabauty

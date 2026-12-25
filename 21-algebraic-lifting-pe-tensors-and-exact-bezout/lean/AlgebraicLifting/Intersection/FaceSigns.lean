import AlgebraicLifting.Intersection.FacePivot

/-! # Finite systems of homogeneous linear comparisons -/

namespace AlgebraicLifting.Intersection

variable {Γ ι : Type} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

theorem sign_pivot (v : ι → Γ) (s : Finset (ι → ℤ)) (t : Finset ι) (j : ι) :
    ∃ a : ι → ℤ, 0 < a j ∧ ∀ b ∈ s,
      |b j • ∑ i ∈ t, a i • v i| ≤ |a j • ∑ i ∈ t, b i • v i| := by
  classical
  let T := (insert (fun _ => (1 : ℤ)) s).filter (fun b => b j ≠ 0)
  have ht : T.Nonempty := ⟨fun _ => 1,by simp [T]⟩
  obtain ⟨a,ha,hmin⟩ := pivot_minimum ht (fun b => |b j|)
    (fun b => |∑ i ∈ t, b i • v i|) (fun b hb => abs_pos.mpr (Finset.mem_filter.mp hb).2)
  have hj := (Finset.mem_filter.mp ha).2
  refine ⟨fun i => (a j).sign * a i, ?_, ?_⟩
  · dsimp only
    rw [Int.sign_mul_self,Int.natCast_natAbs]; exact abs_pos.mpr hj
  intro b hb
  by_cases hbj : b j = 0
  · rw [hbj,zero_smul,abs_zero]; exact abs_nonneg _
  have hsum : (∑ i ∈ t, ((a j).sign * a i) • v i) =
      (a j).sign • ∑ i ∈ t, a i • v i := by simp only [Finset.smul_sum,smul_smul]
  dsimp only
  rw [hsum, abs_zsmul, abs_zsmul, abs_zsmul, Int.abs_sign_of_ne_zero hj,one_smul,
    Int.sign_mul_self,Int.natCast_natAbs,abs_abs]
  exact hmin b (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hb,hbj⟩)

def eliminate (j : ι) (a b : ι → ℤ) (i : ι) : ℤ :=
  a j * b i - b j * a i

theorem eliminate_sum {M : Type} [AddCommGroup M] [DecidableEq ι]
    (j : ι) (t : Finset ι) (hj : j ∉ t) (a b : ι → ℤ) (v : ι → M) :
    (∑ i ∈ t, eliminate j a b i • v i) =
    a j • (∑ i ∈ insert j t, b i • v i) - b j • ∑ i ∈ insert j t, a i • v i := by
  rw [Finset.sum_insert hj, Finset.sum_insert hj, smul_add, smul_add,
    smul_comm (a j) (b j), add_sub_add_left_eq_sub]
  simp only [eliminate,sub_smul,Finset.sum_sub_distrib,Finset.smul_sum,smul_smul]

theorem restore_sum [DecidableEq ι] (j : ι) (t : Finset ι) (hj : j ∉ t)
    (a b w : ι → ℤ) (N c : ℤ) :
    (∑ i ∈ insert j t, b i * (if i = j then c - N * (∑ k ∈ t, a k * w k)
      else N * a j * w i)) = N * (∑ i ∈ t, eliminate j a b i * w i) + b j * c := by
  rw [Finset.sum_insert hj, ite_eq_left rfl]
  have hs : (∑ i ∈ t, b i * (if i = j then c - N * (∑ k ∈ t, a k * w k)
      else N * a j * w i)) = ∑ i ∈ t, b i * (N * a j * w i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [ite_eq_right (show i ≠ j from fun he => hj (he ▸ hi))]
  rw [hs,mul_sub,sub_add_eq_add_sub,add_comm,add_sub_right_comm,add_left_inj]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold eliminate
  ring

theorem signs_on (v : ι → Γ) (s : Finset (ι → ℤ)) (t : Finset ι) :
    ∃ w : ι → ℤ, ∀ a ∈ s, RealizesSign (∑ i ∈ t, a i • v i) (∑ i ∈ t, a i * w i) := by
  classical
  induction t using Finset.induction_on generalizing s with
  | empty => exact ⟨0,by simp [RealizesSign]⟩
  | @insert j t hj ih =>
    obtain ⟨a,ha,hm⟩ := sign_pivot v s (insert j t) j
    obtain ⟨w,hw⟩ := ih (s.image (eliminate j a))
    obtain ⟨c,hc⟩ := exists_sign (∑ i ∈ insert j t, a i • v i)
    let N := (∑ b ∈ s, |b j * c|) + 1
    refine ⟨fun i => if i = j then c - N * (∑ k ∈ t, a k * w k) else N * a j * w i,
      fun b hb => ?_⟩
    have hN : |b j * c| < N := by
      exact lt_add_of_le_of_pos (Finset.single_le_sum (f := fun a : ι → ℤ => |a j * c|)
        (fun _ _ => abs_nonneg _) hb) one_pos
    have he := hw _ (Finset.mem_image_of_mem (eliminate j a) hb)
    rw [eliminate_sum j t hj] at he
    rw [restore_sum j t hj]
    exact (he.recover (hc.smul (b j)) (hm b hb) hN).descale ha

/-- A finite pattern of signs in any ordered abelian group is realized
by integer weights. The group need not be Archimedean. -/
theorem integralSigns [Fintype ι] (v : ι → Γ) (s : Finset (ι → ℤ)) :
    ∃ w : ι → ℤ, ∀ a ∈ s,
      ((∑ i, a i • v i) = 0 ↔ (∑ i, a i * w i) = 0) ∧
      (0 < (∑ i, a i • v i) ↔ 0 < (∑ i, a i * w i)) :=
  signs_on v s Finset.univ

end AlgebraicLifting.Intersection

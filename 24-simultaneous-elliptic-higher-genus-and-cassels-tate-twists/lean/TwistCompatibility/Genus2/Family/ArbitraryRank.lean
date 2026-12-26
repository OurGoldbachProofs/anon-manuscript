import TwistCompatibility.Genus2.Family.ArbitraryBlocks

noncomputable section
namespace TwistCompatibility.Genus2.Curves.CurveF.Many
open TwistCompatibility.Genus2.Curves.Pullback

variable {ps : List ℕ} {p : ℕ} {d : ℤ}

theorem high_rank (n : ℕ) (z : Fin 2) : rank (high n z) = 4*z.val := by
  fin_cases z
  · change rank [0,0,0,0] = 0
    decide
  · change rank [2^n,2^(n+1),2^(n+2),2^(n+3)] = 4
    simp [rank,eliminate,clearPivot,Nat.log2_two_pow]

theorem high_bound (n : ℕ) (z : Fin 2) (y : ℕ) (hy : y ∈ high n z) :
    y < 2^(n+4) ∧ ∀ i : Fin n, y.testBit i.val = false := by
  unfold high at hy
  split at hy
  · have hh : y = 0 := by simpa using hy
    subst y
    simp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl
  all_goals
    refine ⟨Nat.pow_lt_pow_right (by decide) (by omega),fun i => ?_⟩
    exact Nat.testBit_two_pow_of_ne (by omega)

def baseRows (d : ℤ) := rows model.old charts (fun p => scalar p d)
def contribution (z : Fin 2) := 4 - 4*z.val
def extra (ps : List ℕ) (d : ℤ) := (ps.map fun p => contribution (CurveH.symbol p d)).sum

theorem empty : equations [] d = baseRows d := by
  have h : Admissible [] := ⟨by simp,by simp,by simp⟩
  rw [normalize h,assemble,List.append_nil,baseRows,rows,List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro q hq
  rw [normalizedBasis,ite_eq_left hq]

theorem next_width : width (ps ++ [p]) = width ps + 4 := by
  simp [width]
  omega

theorem append_step (hs : Admissible (ps ++ [p]))
    (hb : ∀ x ∈ equations ps d, x < 2^width ps) :
    (∀ x ∈ equations (ps ++ [p]) d, x < 2^width (ps ++ [p])) ∧
    nullity (width (ps ++ [p])) (equations (ps ++ [p]) d) =
      nullity (width ps) (equations ps d) + contribution (CurveH.symbol p d) := by
  rw [new_system hs,next_width]
  let n := width ps
  let z := CurveH.symbol p d
  have ht : ∀ x ∈ equations ps d ++ high n z, x < 2^(n+4) := by
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact (hb x h).trans (Nat.pow_lt_pow_right (by decide) (by unfold n;omega))
    exact (high_bound _ _ _ h).1
  refine ⟨ht,?_⟩
  have hk : rank (equations ps d) ≤ n := by
    rw [rank_eq _ _ hb]
    simpa using Matrix.rank_le_card_width (matrix (width ps) (equations ps d))
  have hr := Decoupled.independent hb (v := high n z)
    (fun y hy => (high_bound n z y hy).2)
  change nullity (n+4) (equations ps d ++ high n z) = nullity n (equations ps d) + contribution z
  unfold nullity
  rw [← nullity_eq _ _ ht,← nullity_eq _ _ hb,hr,high_rank,contribution]
  unfold n at *
  omega

/-- No restriction on the number of primes. The matrix includes one place
and four new scalar coordinates for every entry of the list. -/
theorem exact_shift (hs : Admissible ps) (hb : ∀ x ∈ baseRows d, x < 2^20) :
    (∀ x ∈ equations ps d, x < 2^width ps) ∧
    nullity (width ps) (equations ps d) = unreduced model charts d + extra ps d := by
  induction ps using List.reverseRecOn with
  | nil =>
    rw [empty]
    exact ⟨hb,by rw [extra]; simp; rfl⟩
  | append_singleton ts p ih =>
    obtain ⟨ht,he⟩ := ih (append_iff.mp hs).1
    obtain ⟨h₁,h₂⟩ := append_step hs ht
    refine ⟨h₁,?_⟩
    rw [h₂,he]
    simp [extra,add_assoc]

theorem unramified_rows (hd : d.natAbs.Prime) (hn : d.natAbs ∉ 2 :: model.old) :
    binaryRows model charts (index (newKey d)) = baseRows d := by
  exact SignedPrimes.row_eq model charts d _ ((SignedPrimes.lookup _).2.trans
    (SignedPrimes.digits_eq (a := 7) (b := 31) (by decide) (by decide)
      (by decide) (by decide) hd hn))

theorem bounded_fresh (hd : d.natAbs.Prime) (hn : d.natAbs ∉ 2 :: model.old) :
    ∀ x ∈ baseRows d, x < 2^20 := by
  rw [← unramified_rows hd hn]
  have h := verified
  simp only [validated,Bool.and_eq_true,List.all_eq_true,List.mem_range] at h
  exact bounded_spec.mp (h.1.2 _ (index_key _).1).2

theorem bounded_exception (he : d.natAbs ∈ 1 :: 2 :: model.old) :
    (∀ x ∈ baseRows d, x < 2^20) ∧ 4 ≤ unreduced model charts d := by
  have h := verified
  simp only [validated,Bool.and_eq_true,List.all_eq_true] at h
  have ht : wholeCheck model charts d = true := by
    have ha := h.2 d.natAbs he
    rcases Int.natAbs_eq_iff.mp (show d.natAbs = d.natAbs from rfl) with e|e
    · exact e.symm ▸ ha.1
    · exact e.symm ▸ ha.2
  rw [whole_eq ht]
  simp only [wholeCheck,Bool.and_eq_true] at ht
  exact ⟨bounded_spec.mp ht.1.2,by omega⟩

theorem signed_units : unreduced model charts 1 = 8 ∧ unreduced model charts (-1) = 8 := by
  rw [whole_eq (show wholeCheck model charts 1 = true by decide +kernel),
    whole_eq (show wholeCheck model charts (-1) = true by decide +kernel)]
  decide +kernel

end TwistCompatibility.Genus2.Curves.CurveF.Many

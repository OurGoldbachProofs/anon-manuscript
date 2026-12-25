import AlgebraicLifting.OddTensor.LinearDensity

/-! # Counting invariant tensors directly from the action on slots -/

noncomputable section
namespace AlgebraicLifting.OddTensor
open MvPolynomial MulAction
variable {A K S : Type} [Field K] {d p D r k : ℕ}
    {G : Subgroup (Equiv.Perm (Fin (d+1)))}

omit [Field K] in
theorem symmetryOfTransitive (hg : IsPretransitive G (Fin (d+1)))
    {T : (Fin (d+1) → A) → K} (hi : PositionInvariant G T) : SlotSymmetry T := by
  intro j
  obtain ⟨g,hg⟩ := exists_smul_eq G (0 : Fin (d+1)) j
  exact ⟨g.val, hg, fun a => hi a g⟩

variable [Fintype A] [Fintype S]

/-- Off the pure words all entries are constant on the parameter family. -/
theorem constantFiber (hd : 0 < d) (hg : IsPretransitive G (Fin (d+1)))
    (T : S → (Fin (d+1) → A) → K) (t : S → A → K) (ht : Function.Injective t)
    (hi : ∀ a, PositionInvariant G (T a)) (he : ∀ a i, T a (fun _ => i) = t a i)
    (hc : ∀ a b u, ¬ Pure u → T a u = T b u)
    (s : Finset A) (w : ↥s → K) (hw : ∀ a i, t a i.val = w i)
    (hr : ∀ a, RowBasis (flat (T a)) s) : Fintype.card S ≤ 1 := by
  apply Fintype.card_le_one_iff.mpr
  intro a b
  have h : T a = T b := by
    apply constantUnique hd (symmetryOfTransitive hg (hi a)) s (hr a) (hr b)
    intro u hu
    by_cases hp : Pure u
    · obtain ⟨i,rfl⟩ := hp
      obtain ⟨_,h⟩ := hu.resolve_right (not_not.mpr ⟨i,rfl⟩)
      rw [he, he, hw a ⟨i,h⟩, hw b ⟨i,h⟩]
    exact hc a b u hp
  apply ht
  funext i
  rw [← he, ← he, h]

variable [CharP K p] [Fact p.Prime]

theorem sylowGeometricLaw (P : Sylow p G) (hP : IsPretransitive P (Fin (d+1)))
    (T : (Fin (d+1) → A) → MvPolynomial A K) (hi : PositionInvariant G T)
    (he : ∀ i, T (fun _ => i) = X i) : GeometricLaw (flat T) (d+1) := by
  intro E _ _ t
  let _ := charP_of_injective_ringHom (algebraMap K E).injective p
  apply flattenLaw (aeval t ∘ T)
  intro y
  have h := sylowDiag (mixed_of_sylow P hP) (aeval t ∘ T)
    (fun a g => congrArg (aeval t) (hi a g)) y
  simpa only [Function.comp_apply, he, aeval_X] using h

theorem sylowDegree (hd : 0 < d) (P : Sylow p G) (hP : IsPretransitive P (Fin (d+1))) :
    p ∣ d+1 := by
  obtain ⟨e,he,eq⟩ := ((sylow_transitive_iff_power (by omega) P).mp hP).2
  rw [eq]
  exact dvd_pow_self _ (by omega)

theorem sylowGrid (hd : 0 < d) (P : Sylow p G) (hP : IsPretransitive P (Fin (d+1)))
    (T : (Fin (d+1) → A) → MvPolynomial A K) (hi : PositionInvariant G T)
    (he : ∀ i, T (fun _ => i) = X i) (hD : 0 < D) (h : ∀ u, (T u).totalDegree ≤ D)
    (hr : r ≤ Fintype.card A) (V : Finset K) (t : S → A → K) (ht : Function.Injective t)
    (hv : ∀ a i, t a i ∈ V) (hl : ∀ a, (flat (eval (t a) ∘ T)).rank ≤ r) :
    Fintype.card S ≤ ((r+1)*D) ^ (Fintype.card A - r) * V.card ^ r :=
  chartFree (flat T) (fun i b => h (Fin.cons i b)) hD (sylowDegree hd P hP)
    (Nat.succ_pos d) (sylowGeometricLaw P hP T hi he) hr V t ht hv hl

theorem sylowPower [Finite K] (hd : 0 < d) (P : Sylow p G) (hP : IsPretransitive P (Fin (d+1)))
    (T : (Fin (d+1) → A) → MvPolynomial A K) (hi : PositionInvariant G T)
    (he : ∀ i, T (fun _ => i) = X i) (h : ∀ u, (T u).totalDegree ≤ 1)
    (hk : 0 < k) (hr : k*r ≤ Fintype.card A) :
    Nat.card (LowRank (flat T) r) ^ k ≤
      (k*r+1) ^ (Fintype.card A - k*r) * Nat.card K ^ (k^2*r) :=
  subexponential (flat T) (fun i b => h (Fin.cons i b)) (sylowDegree hd P hP)
    (Nat.succ_pos d) (sylowGeometricLaw P hP T hi he) hk hr

end AlgebraicLifting.OddTensor

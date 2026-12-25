import TwistCompatibility.Genus2.Family.IntegerTwists

noncomputable section
namespace TwistCompatibility.Genus2.Curves.CurveH

open Module LinearMap

local notation "𝔹" => ZMod 2

/-- A signed new prime determines this tuple without reference to a prime search. -/
def newKey (t : ℤ) : Key :=
  (realIndex t, twoIndex t, symbol 3 t, symbol 5 t, symbol 61 t)

/-- The two old-place computations use the full matrix for units and exceptional
primes, and the reduced active matrix for a new prime. For a composite twist prime
to six the deleted prime is the smallest prime factor. -/
def normalized (t : ℤ) : ℕ :=
  if t.natAbs = 1 ∨ t.natAbs ∈ 2 :: model.old then unreduced model charts t - 4
  else if t.natAbs.Prime then reduced model charts (index (newKey t))
  else finrank 𝔹 (ker (matrixAt t t.natAbs.minFac))

/-- Algebraic matrix convention on twists prime to six and signed prime twists. -/
def sAlg (d : ℤ) : ℕ := normalized (squarefreePart d)

theorem squarefree_value {d : ℤ} (h : Squarefree d) : sAlg d = normalized d := by
  simp [sAlg, squarefreePart, h]

theorem new_prime_value {d : ℤ} (hp : d.natAbs.Prime)
    (hn : d.natAbs ∉ 2 :: model.old) :
    sAlg d = reduced model charts (index (newKey d)) := by
  rw [squarefree_value (Int.squarefree_natAbs.mp hp.prime.squarefree)]
  simp [normalized, hp, hn, hp.ne_one]

theorem direct_bound {t : ℤ} (h : t.natAbs = 1 ∨ t.natAbs ∈ 2 :: model.old) :
    2 ≤ unreduced model charts t - 4 := by
  rcases h with hu | he
  · rcases Int.natAbs_eq_iff.mp hu with h | h
    · rw [h]
      change 2 ≤ unreduced model charts 1 - 4; rw [signed_units.1]
    · rw [h]
      change 2 ≤ unreduced model charts (-1) - 4; rw [signed_units.2]
  · have hm : unreduced model charts t - 4 ∈ oldList model charts := by
      apply List.mem_flatMap.mpr
      refine ⟨t.natAbs, he, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases Int.natAbs_eq_iff.mp (show t.natAbs = t.natAbs from rfl) with h | h
      · exact .inl (congrArg (fun x => unreduced model charts x - 4) h)
      · exact .inr (congrArg (fun x => unreduced model charts x - 4) h)
    rw [descent.old] at hm
    exact of_decide_eq_true (List.all_eq_true.mp
      (show [3,3,3,3,2,2,2,2,2,2].all (fun n : ℕ => decide (2 ≤ n)) = true by decide) _ hm)

theorem normalized_bound {t : ℤ} (hs : Squarefree t)
    (h : t.natAbs.Coprime 6 ∨ t.natAbs.Prime) : 2 ≤ normalized t := by
  rw [normalized]
  split
  · exact direct_bound (by assumption)
  · rename_i hn
    split
    · exact descent.minimum.2 ⟨newKey t, rfl⟩
    · rename_i hp
      exact (delete_prime hs (h.resolve_right hp) (not_or.mp hn).1).2.2.2.2.2.2

theorem all_coprime (d : ℤ) (h : d.natAbs.Coprime 6) : 2 ≤ sAlg d :=
  normalized_bound (squarefreePart_spec d).1 (.inl (retains_coprime h))

theorem signed_prime {d : ℤ} (hp : d.natAbs.Prime) : 2 ≤ sAlg d := by
  have hs := Int.squarefree_natAbs.mp hp.prime.squarefree
  rw [squarefree_value hs]
  exact normalized_bound hs (.inr hp)

theorem every_prime (q : ℕ) (hp : q.Prime) : 2 ≤ sAlg q ∧ 2 ≤ sAlg (-(q : ℤ)) :=
  ⟨signed_prime (by simpa), signed_prime (by simpa)⟩

end TwistCompatibility.Genus2.Curves.CurveH

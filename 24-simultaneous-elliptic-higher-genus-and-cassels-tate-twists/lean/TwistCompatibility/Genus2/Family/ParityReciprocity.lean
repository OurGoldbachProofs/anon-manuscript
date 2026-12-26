import TwistCompatibility.Genus2.Family.ParityReciprocityTerms

noncomputable section
namespace TwistCompatibility.Genus2.Curves.CurveH.Comparison
open TwistCompatibility.Elliptic
local notation "𝔹" => ZMod 2

def boundaryPair (i j : ℕ) : 𝔹 :=
  hilb (.real 0) (column 0 i) (column 0 j) + hilb (.dyadic 0) (column 2 i) (column 2 j)

theorem boundary_symm (i j : ℕ) : boundaryPair i j = boundaryPair j i := by
  simp only [boundaryPair,hilb]
  ring

theorem positive_column (j : ℕ) (hj : j ≠ 0) : column 0 j = 0 := by
  funext k
  simp [column,digit,columnCode,realIndex,hj,show ¬(j:ℤ) < 0 by omega]

theorem boundary_special {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    boundaryPair 0 p = Redei.minus p ∧ boundaryPair 2 p = Redei.two p := by
  unfold boundaryPair
  rw [positive_column p hp.ne_zero,column_two_prime hp h2]
  generalize Redei.minus p = a
  generalize Redei.two p = b
  revert a b
  decide +kernel

theorem boundary_odd {p q : ℕ} (hp : p.Prime) (hp' : p ≠ 2) (hq : q.Prime) (hq' : q ≠ 2) :
    boundaryPair p q = Redei.minus p * Redei.minus q := by
  rw [boundaryPair,positive_column p hp.ne_zero,positive_column q hq.ne_zero,
    column_two_prime hp hp',column_two_prime hq hq']
  simp [hilb]

theorem boundary_zero (i : ℕ) (hi : i = 0 ∨ i.Prime) :
    boundaryPair 0 i + oddEntry 0 i + oddEntry i 0 = 0 := by
  rcases hi with rfl | h
  · decide +kernel
  by_cases h2 : i = 2
  · subst i; decide +kernel
  rw [(boundary_special h h2).1,odd_negative h h2,show oddEntry 0 i = 0 by simp [oddEntry],
    add_zero,CharTwo.add_self_eq_zero]

theorem boundary_two (i : ℕ) (hi : i = 0 ∨ i.Prime) :
    boundaryPair 2 i + oddEntry 2 i + oddEntry i 2 = 0 := by
  rcases hi with rfl | h
  · decide +kernel
  by_cases h2 : i = 2
  · subst i; decide +kernel
  rw [(boundary_special h h2).2,odd_two h h2,show oddEntry 2 i = 0 by simp [oddEntry],
    add_zero,CharTwo.add_self_eq_zero]

theorem cancellation (i j : ℕ) (hi : i = 0 ∨ i.Prime) (hj : j = 0 ∨ j.Prime) :
    boundaryPair i j + oddEntry i j + oddEntry j i +
      (if i = j then Redei.minus i else 0) = 0 := by
  by_cases hi₀ : i = 0
  · subst i; simp [boundary_zero j hj,Redei.minus]
  by_cases hi₂ : i = 2
  · subst i; simp [boundary_two j hj,Redei.minus]
  by_cases hj₀ : j = 0
  · subst j
    rw [boundary_symm,ite_eq_right hi₀,add_zero,add_right_comm,boundary_zero i hi]
  by_cases hj₂ : j = 2
  · subst j
    rw [boundary_symm,ite_eq_right hi₂,add_zero,add_right_comm,boundary_two i hi]
  have hp := hi.resolve_left hi₀
  have hq := hj.resolve_left hj₀
  rw [boundary_odd hp hi₂ hq hj₂]
  by_cases h : i = j
  · subst j
    rw [odd_self hp hi₂,add_zero,add_zero,ite_eq_left rfl]
    generalize Redei.minus i = a
    revert a
    decide +kernel
  let : Fact i.Prime := ⟨hp⟩
  let : Fact j.Prime := ⟨hq⟩
  rw [ite_eq_right h,add_zero,odd_primes hp hi₂ hq h,odd_primes hq hj₂ hp (Ne.symm h),
    ← Redei.star_reciprocity hi₂ hj₂,Redei.star_symbol hj₂ hi₂ (Ne.symm h),
    ← add_assoc,add_right_comm _ _ (Redei.minus i * Redei.minus j),CharTwo.add_self_eq_zero,zero_add,CharTwo.add_self_eq_zero]

/-- The signed generator at zero is minus one. For every pair the sum
reduces to the real, dyadic and at most two odd symbols. -/
theorem reciprocity (d : ℤ) (S : Finset ℕ) (h0 : 0 ∈ S) (h2 : 2 ∈ S)
    (hs : ∀ p ∈ S, p = 0 ∨ p.Prime) (i j : ↥S) :
    ∑ p : ↥S, hilb (signature d p.val) (column p.val i.val) (column p.val j.val) = 0 := by
  let f := fun p => hilb (signature d p) (column p i.val) (column p j.val)
  have e : (∑ p ∈ S, f p) = ∑ p : ↥S, f p.val := Finset.sum_subtype _ (fun _ => Iff.rfl) _
  rw [← e]
  refine Eq.trans (Finset.sum_congr rfl (fun p hp => local_expansion d (hs p hp) i.val j.val)) ?_
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',h0,h2,i.property,j.property,↓reduceIte]
  exact cancellation _ _ (hs _ i.property) (hs _ j.property)

end TwistCompatibility.Genus2.Curves.CurveH.Comparison

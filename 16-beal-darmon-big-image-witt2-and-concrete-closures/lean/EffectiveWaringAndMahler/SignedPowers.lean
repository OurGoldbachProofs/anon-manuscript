import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveWaringAndMahler.SignedPowers

/-- Zero is allowed, so exact length is equivalent to an upper bound. -/
def signedTerm (k : ℕ) (z : ℤ) := ∃ t : ℤ, z = t^k ∨ z = -(t^k)

def signedSum (k s : ℕ) (n : ℤ) :=
  ∃ l : List ℤ, l.length = s ∧ (∀ z ∈ l, signedTerm k z) ∧ l.sum = n

def signedBasis (k s : ℕ) := ∀ n, signedSum k s n

theorem posTerm (t : ℤ) (k : ℕ) : signedTerm k (t^k) := ⟨t,Or.inl rfl⟩

theorem negTerm (t : ℤ) (k : ℕ) : signedTerm k (-(t^k)) := ⟨t,Or.inr rfl⟩

theorem joinSigned {k s t : ℕ} {a b : ℤ} (ha : signedSum k s a) (hb : signedSum k t b) :
    signedSum k (s+t) (a+b) := by
  obtain ⟨l,hl,pl,rfl⟩ := ha
  obtain ⟨m,hm,pm,rfl⟩ := hb
  refine ⟨l++m, by simp [hl,hm], ?_, List.sum_append⟩
  intro z hz
  exact (List.mem_append.mp hz).elim (pl z) (pm z)

theorem padSigned {k s t : ℕ} {n : ℤ} (h : signedSum k s n) (hst : s ≤ t) (hk : k ≠ 0) :
    signedSum k t n := by
  have aux : signedSum k (t-s) 0 := by
    refine ⟨List.replicate (t-s) 0, by simp, ?_, by simp⟩
    intro z hz
    exact ⟨0,Or.inl (by rw [(List.mem_replicate.mp hz).2, zero_pow hk])⟩
  simpa only [Nat.add_sub_of_le hst,add_zero] using joinSigned h aux

theorem twoIsPossible : signedSum 2 2 2 := by
  refine ⟨[1,1],rfl,?_,by norm_num⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_self]
  rintro _ rfl
  exact ⟨1,by norm_num⟩

theorem integerSquareResidues (x : ℤ) : x^2 % 8 = 0 ∨ x^2 % 8 = 1 ∨ x^2 % 8 = 4 := by
  have h : x ≡ x%8 [ZMOD 8] := by simp [Int.ModEq]
  have he : x^2 % 8 = (x%8)^2 % 8 := h.pow 2
  rw [he]
  have := Int.emod_nonneg x (by decide : (8:ℤ) ≠ 0)
  have := Int.emod_lt_of_pos x (by decide : (0:ℤ) < 8)
  interval_cases x%8 <;> decide

theorem sixObstruction : ¬ signedSum 2 2 6 := by
  rintro ⟨l,hl,hp,he⟩
  obtain ⟨a,b,rfl⟩ : ∃ a b, l = [a,b] := by
    rcases l with _ | ⟨a, _ | ⟨b, _ | t⟩⟩ <;> simp_all
  obtain ⟨x,hx⟩ := hp a (by simp)
  obtain ⟨y,hy⟩ := hp b (by simp)
  have rx := integerSquareResidues x
  have ry := integerSquareResidues y
  have px := sq_nonneg x
  have py := sq_nonneg y
  simp only [List.sum_cons,List.sum_nil,add_zero] at he
  rcases hx with h | h <;> rcases hy with g | g <;> omega

theorem threeSquarePattern (x y z : ℤ) (hz : signedTerm 2 z) :
    signedSum 2 3 (x^2-y^2+z) := by
  refine ⟨[x^2,-(y^2),z],rfl,?_,by simp; ring⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl | rfl | rfl)
  · exact posTerm _ _
  · exact negTerm _ _
  · exact hz

theorem signedSquares : signedBasis 2 3 := by
  intro n
  let a := n/4
  rcases (show n = 4*a ∨ n = 4*a+1 ∨ n = 4*a+2 ∨ n = 4*a+3 by unfold a; omega)
    with h | h | h | h
  · convert threeSquarePattern (a+1) (a-1) 0 ⟨0,by norm_num⟩ using 1
    rw [h]; ring
  · convert threeSquarePattern (2*a+1) (2*a) 0 ⟨0,by norm_num⟩ using 1
    rw [h]; ring
  · convert threeSquarePattern (2*a+1) (2*a) 1 ⟨1,by norm_num⟩ using 1
    rw [h]; ring
  · convert threeSquarePattern (a+2) a (-1) ⟨1,by norm_num⟩ using 1
    rw [h]; ring

theorem leastSquares (s : ℕ) (hs : signedBasis 2 s) : 3 ≤ s := by
  by_contra! hh
  exact sixObstruction (padSigned (hs 6) (by omega) (by decide))

theorem signedCubeResidues (z : ℤ) (h : signedTerm 3 z) :
    z%9 = 0 ∨ z%9 = 1 ∨ z%9 = 8 := by
  obtain ⟨x,rfl⟩ : ∃ x : ℤ, z = x^3 := by
    obtain ⟨y,hy|hy⟩ := h
    · exact ⟨y,hy⟩
    · exact ⟨-y,by rw [hy];ring⟩
  have he : x^3 % 9 = (x%9)^3 % 9 := (show x ≡ x%9 [ZMOD 9] by simp [Int.ModEq]).pow 3
  rw [he]
  have := Int.emod_nonneg x (by decide : (9:ℤ) ≠ 0)
  have := Int.emod_lt_of_pos x (by decide : (0:ℤ) < 9)
  interval_cases x%9 <;> decide

theorem threeCubeExclusion (n : ℤ) (hn : n%9 = 4 ∨ n%9 = 5) :
    ¬ signedSum 3 3 n := by
  rintro ⟨l,hl,hp,he⟩
  obtain ⟨a,b,c,rfl⟩ : ∃ a b c, l = [a,b,c] := by
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c,_ | t⟩⟩⟩ <;> simp_all
  have ha := signedCubeResidues a (hp a (by simp))
  have hb := signedCubeResidues b (hp b (by simp))
  have hc := signedCubeResidues c (hp c (by simp))
  simp only [List.sum_cons,List.sum_nil,add_zero] at he
  omega

theorem fourNecessary (s : ℕ) (hs : signedBasis 3 s) : 4 ≤ s := by
  by_contra! hh
  exact threeCubeExclusion 4 (by decide) (padSigned (hs 4) (by omega) (by decide))

theorem fifthCubeCorrection (n : ℤ) : 6 ∣ n-n^3 := by
  apply Int.modEq_iff_dvd.mp
  have h : n ≡ n%6 [ZMOD 6] := by simp [Int.ModEq]
  apply (h.pow 3).trans
  apply Int.ModEq.trans _ h.symm
  have := Int.emod_nonneg n (by decide : (6:ℤ) ≠ 0)
  have := Int.emod_lt_of_pos n (by decide : (0:ℤ) < 6)
  interval_cases n%6 <;> decide

theorem fiveSignedCubes : signedBasis 3 5 := by
  intro n
  obtain ⟨x,hx⟩ := fifthCubeCorrection n
  refine ⟨[n^3,(x+1)^3,(x-1)^3,-(x^3),-(x^3)],rfl,?_,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false,or_self]
    rintro _ (rfl | rfl | rfl | rfl)
    · exact posTerm _ _
    · exact posTerm _ _
    · exact posTerm _ _
    · exact negTerm _ _
  · simp only [List.sum_cons,List.sum_nil]
    linarith

end EffectiveWaringAndMahler.SignedPowers

#print axioms EffectiveWaringAndMahler.SignedPowers.posTerm
#print axioms EffectiveWaringAndMahler.SignedPowers.negTerm
#print axioms EffectiveWaringAndMahler.SignedPowers.joinSigned
#print axioms EffectiveWaringAndMahler.SignedPowers.padSigned
#print axioms EffectiveWaringAndMahler.SignedPowers.twoIsPossible
#print axioms EffectiveWaringAndMahler.SignedPowers.integerSquareResidues
#print axioms EffectiveWaringAndMahler.SignedPowers.sixObstruction
#print axioms EffectiveWaringAndMahler.SignedPowers.threeSquarePattern
#print axioms EffectiveWaringAndMahler.SignedPowers.signedSquares
#print axioms EffectiveWaringAndMahler.SignedPowers.leastSquares
#print axioms EffectiveWaringAndMahler.SignedPowers.signedCubeResidues
#print axioms EffectiveWaringAndMahler.SignedPowers.threeCubeExclusion
#print axioms EffectiveWaringAndMahler.SignedPowers.fourNecessary
#print axioms EffectiveWaringAndMahler.SignedPowers.fifthCubeCorrection
#print axioms EffectiveWaringAndMahler.SignedPowers.fiveSignedCubes

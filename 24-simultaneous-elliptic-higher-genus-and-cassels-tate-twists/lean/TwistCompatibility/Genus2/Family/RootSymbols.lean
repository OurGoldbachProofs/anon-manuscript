import TwistCompatibility.Genus2.Family.Signs
import TwistCompatibility.Genus2.Family.IntegerTwists

noncomputable section
namespace TwistCompatibility.Genus2.Curves.CurveH

section

variable {p : ℕ} {t : ℤ}

theorem unit_criterion (hp : p.Prime) {u : ℤ} (h : ¬p ∣ u.natAbs) :
    u.gcd (p : ℤ) = 1 := by
  simpa [Int.gcd] using (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr h)).gcd_eq_one

theorem factors_units (hp : p.Prime) (hn : p ∉ 2 :: model.old)
    (u : ℤ) (hu : u ∈ [-1,1,2,3,5,11,61]) : u.gcd (p : ℤ) = 1 := by
  apply unit_criterion hp
  change p ∉ [2,3,5,11,61] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hn hu
  rcases hu with hu|hu|hu|hu|hu|hu|hu <;> subst u
  · exact hp.not_dvd_one
  · exact hp.not_dvd_one
  · exact fun h => hn.1 (((Nat.dvd_prime (show Nat.Prime 2 by decide)).mp h).resolve_left hp.ne_one)
  · exact fun h => hn.2.1 (((Nat.dvd_prime (show Nat.Prime 3 by decide)).mp h).resolve_left hp.ne_one)
  · exact fun h => hn.2.2.1 (((Nat.dvd_prime (show Nat.Prime 5 by decide)).mp h).resolve_left hp.ne_one)
  · exact fun h => hn.2.2.2.1 (((Nat.dvd_prime (show Nat.Prime 11 by decide)).mp h).resolve_left hp.ne_one)
  · exact fun h => hn.2.2.2.2 (((Nat.dvd_prime (show Nat.Prime 61 by decide)).mp h).resolve_left hp.ne_one)

theorem leading_unit (hp : p.Prime) (hn : p ∉ 2 :: model.old)
    (ht : Squarefree t) (hd : p ∣ t.natAbs) : (2 * (t / p)).gcd (p : ℤ) = 1 := by
  apply unit_criterion hp
  rw [Int.natAbs_mul, Int.natAbs_ediv_of_dvd (Int.natCast_dvd.mpr hd),
    Int.natAbs_natCast, hp.dvd_mul, Nat.dvd_div_iff_mul_dvd hd]
  refine not_or.mpr ⟨?_, Nat.squarefree_iff_prime_squarefree.mp (Int.squarefree_natAbs.mpr ht) p hp⟩
  exact fun h => hn (List.mem_cons.mpr
    (.inl (((Nat.dvd_prime (show Nat.Prime 2 by decide)).mp h).resolve_left hp.ne_one)))

theorem symbol_character {u : ℤ} (hu : u.gcd (p : ℤ) = 1) :
    jacobiSym u p = character (symbol p u) := by
  rcases jacobiSym.eq_one_or_neg_one hu with h | h <;> simp [h,character,symbol]

theorem weight_symbol (hp : p.Prime) (hn : p ∉ 2 :: model.old)
    {x : ℕ} (hx : x ∈ cells) :
    jacobiSym (representative x) p = weight x
      [character (symbol p (-1)), character (symbol p 2), character (symbol p 3),
       character (symbol p 5), character (symbol p 11), character (symbol p 61)] := by
  rw [beq_iff_eq.mp (List.all_eq_true.mp weights x hx)]
  unfold weight
  rw [jacobiSym.list_prod_left]
  have hj (b : Bool) (z : ℤ) :
      jacobiSym (if b then z else 1) p = if b then jacobiSym z p else 1 := by
    cases b <;> simp
  simp only [List.zipIdx_cons,List.zipIdx_nil,List.map_cons,List.map_nil,hj]
  rw [symbol_character (factors_units hp hn (-1) (by decide)),
    symbol_character (factors_units hp hn 2 (by decide)),
    symbol_character (factors_units hp hn 3 (by decide)),
    symbol_character (factors_units hp hn 5 (by decide)),
    symbol_character (factors_units hp hn 11 (by decide)),
    symbol_character (factors_units hp hn 61 (by decide))]

theorem masked_unit (hp : p.Prime) (hn : p ∉ 2 :: model.old)
    (ht : Squarefree t) (hd : p ∣ t.natAbs) {x : ℕ} (hx : x ∈ cells)
    {z : ℤ} (hz : z ∈ [1,2,11]) :
    parity (x &&& (freshIndex p t).val) =
      (symbol p (2 * (t / p) * (representative x * z^2))).val := by
  have hz' := factors_units hp hn z (by simp at hz ⊢; tauto)
  have he := unit_signs (symbol p (-1)) (symbol p 2) (symbol p 3) (symbol p 5)
    (symbol p 11) (symbol p 61) (symbol p (2*(t/p)))
  refine (beq_iff_eq.mp (List.all_eq_true.mp he x hx)).trans ?_
  have hfs := weight_symbol hp hn hx
  have hlu := symbol_character (leading_unit hp hn ht hd)
  have hs : jacobiSym (z^2) p = 1 := by
    rw [sq, jacobiSym.mul_left, ←sq, jacobiSym.sq_one hz']
  have hi : jacobiSym (2 * (t / p) * (representative x * z^2)) p =
      rootSign (symbol p (-1)) (symbol p 2) (symbol p 3) (symbol p 5)
        (symbol p 11) (symbol p 61) (symbol p (2 * (t/p))) x := by
    rw [jacobiSym.mul_left, jacobiSym.mul_left (representative x), hs, mul_one, hfs, hlu, mul_comm, rootSign]
  generalize h : rootSign _ _ _ _ _ _ _ _ = r at *
  unfold symbol
  rw [hi]
  by_cases hr : r = 1 <;> simp [hr]

end

/-- At a fresh ramified place each nonzero root difference contributes one
valuation digit and the quadratic character of the unit of 2t times the difference. -/
def ramifiedCell (p : ℕ) (t : ℤ) (i : Fin 4) (j : Fin 5) : ℕ :=
  let a := rootDiff i.val j.val
  if a = 0 then 0 else 2 + (symbol p (2 * (t / p) * a)).val

def ramifiedRoots (p : ℕ) (t : ℤ) :=
  List.ofFn fun i => rootRow i (ramifiedCell p t)

theorem ramified_roots {p : ℕ} {t : ℤ} (hp : p.Prime) (hn : p ∉ 2 :: model.old)
    (ht : Squarefree t) (hd : p ∣ t.natAbs) :
    ramifiedRoots p t = freshRows (freshIndex p t).val := by
  have he : ramifiedCell p t = freshCell (freshIndex p t).val := by
    funext i j
    dsimp only [ramifiedCell, freshCell]
    rcases factored i j with ⟨_,hx,ha⟩ | ⟨hx,hx',ha,z,hz,h⟩
    · simp [hx,ha]
    · rw [ite_eq_right ha, ite_eq_right (by simpa using hx'), h, masked_unit hp hn ht hd hx hz]
  rw [ramifiedRoots, he, fresh_encoding]

theorem fresh_valuation {p : ℕ} {t : ℤ} (hp : p.Prime) (hn : p ∉ 2 :: model.old)
    (ht : Squarefree t) (hd : p ∣ t.natAbs) :
    Function.Bijective (matrix 4 ((ramifiedRoots p t).map (· >>> 4))).mulVecLin := by
  rw [ramified_roots hp hn ht hd]
  exact delete_good _

end TwistCompatibility.Genus2.Curves.CurveH

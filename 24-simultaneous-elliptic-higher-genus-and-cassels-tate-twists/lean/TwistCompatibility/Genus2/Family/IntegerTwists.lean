import TwistCompatibility.Genus2.Family.Localization

noncomputable section
namespace TwistCompatibility.Genus2.Curves.CurveH

open Module LinearMap
open scoped Classical

local notation "𝔹" => ZMod 2

/-- Square factors are removed before selecting any ramified prime. -/
def squarefreePart (d : ℤ) : ℤ :=
  if Squarefree d then d else (exists_sq_mul_squarefree d).choose_spec.choose

theorem squarefreePart_spec (d : ℤ) :
    Squarefree (squarefreePart d) ∧ ∃ r : ℤ, r^2 * squarefreePart d = d := by
  rw [squarefreePart]
  split
  · rename_i h
    exact ⟨h,1,by simp⟩
  · have h := (exists_sq_mul_squarefree d).choose_spec.choose_spec
    exact ⟨h.2,_,h.1⟩

theorem retains_coprime {d : ℤ} (h : d.natAbs.Coprime 6) :
    (squarefreePart d).natAbs.Coprime 6 := by
  obtain ⟨r,hr⟩ := (squarefreePart_spec d).2
  exact Nat.Coprime.coprime_dvd_left
    (show (squarefreePart d).natAbs ∣ d.natAbs by
      conv_rhs => rw [←hr,Int.natAbs_mul]
      exact dvd_mul_left _ _) h

def symbol (p : ℕ) (x : ℤ) : Fin 2 := if jacobiSym x p = 1 then 0 else 1

theorem nonsquare_bit (p : ℕ) [Fact p.Prime] (x : ℤ) (hx : ¬p ∣ x.natAbs) :
    symbol p x = 1 ↔ ¬IsSquare (x : ZMod p) := by
  have hn : (x : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
    exact hx
  simp [symbol, ←jacobiSym.legendreSym.to_jacobiSym,legendreSym.eq_one_iff p hn]

def realIndex (t : ℤ) : Fin 2 := if t < 0 then 1 else 0
def twoIndex (t : ℤ) : Fin 4 := ⟨(t % 8).toNat / 2, by omega⟩

def oddIndex (p : ℕ) (t : ℤ) : Fin 4 :=
  if p ∣ t.natAbs then ⟨2 + (symbol p (t / p)).val,by omega⟩
  else ⟨(symbol p t).val,by omega⟩

/-- The ramified leading coefficient is 2t. The first six bits evaluate
the generators of the root differences. -/
def freshIndex (p : ℕ) (t : ℤ) : Fin 128 :=
  ⟨(symbol p (-1)).val + 2*(symbol p 2).val + 4*(symbol p 3).val +
    8*(symbol p 5).val + 16*(symbol p 11).val + 32*(symbol p 61).val +
    64*(symbol p (2*(t / p))).val, by omega⟩

def signature (t : ℤ) (p : ℕ) : Place :=
  if p = 0 then .real (realIndex t)
  else if p = 2 then .dyadic (twoIndex t)
  else if p = 3 then .three (symbol 3 t)
  else if p = 5 then .five (oddIndex p t)
  else if p = 11 then .eleven (oddIndex p t)
  else if p = 61 then .sixtyOne (oddIndex p t)
  else .fresh (freshIndex p t)

/-- The source with index zero is −1, every other source is the prime itself. -/
def columnCode (p j : ℕ) : ℕ :=
  let a : ℤ := if j = 0 then -1 else j
  if p = 0 then (realIndex a).val
  else if p = 2 then if j = 2 then 4 else (twoIndex a).val
  else if p = j then 2 else (symbol p a).val

def digit (p j k : ℕ) : 𝔹 := if (columnCode p j).testBit k then 1 else 0

def support (t : ℤ) : Finset ℕ := {0,2,3,5,11,61} ∪ t.natAbs.primeFactors

def retained (t : ℤ) (q : ℕ) := (support t).erase q

def matrixAt (t : ℤ) (q : ℕ) :=
  descentMap (fun p : ↥(retained t q) => signature t p.val)
    (fun p j k => digit p.val j.val k)

theorem reduced_bound (t : ℤ) (q : ℕ) (h0 : q ≠ 0) (h3 : q ≠ 3) :
    2 ≤ finrank 𝔹 (ker (matrixAt t q)) := by
  let r : ↥(retained t q) := ⟨0, by simp [retained,support,h0.symm]⟩
  let s : ↥(retained t q) := ⟨3, by simp [retained,support,h3.symm]⟩
  exact map_bound _ r s (realIndex t) (symbol 3 t) rfl rfl _

theorem delete_prime {t : ℤ} (ht : Squarefree t) (hc : t.natAbs.Coprime 6)
    (hu : t.natAbs ≠ 1) :
    let q := t.natAbs.minFac
    q.Prime ∧ q ∣ t.natAbs ∧ t.natAbs.factorization q = 1 ∧ q ≠ 2 ∧ q ≠ 3 ∧
      (∃ rows, (rows = freshRows (freshIndex q t).val ∧ q ∉ model.old ∨
        rows = torsion q (oddIndex q t).val ∧ q ∈ model.old) ∧
        Function.Bijective (matrix 4 (rows.map (· >>> 4))).mulVecLin) ∧
      2 ≤ finrank 𝔹 (ker (matrixAt t q)) := by
  let q := t.natAbs.minFac
  have hp : q.Prime := Nat.minFac_prime hu
  have hd : q ∣ t.natAbs := Nat.minFac_dvd _
  have hn := hp.coprime_iff_not_dvd.mp (Nat.Coprime.coprime_dvd_left hd hc)
  have h2 : q ≠ 2 := fun h => hn (by rw [h]; decide)
  have h3 : q ≠ 3 := fun h => hn (by rw [h]; decide)
  refine ⟨hp, hd, Nat.factorization_eq_one_of_squarefree (Int.squarefree_natAbs.mpr ht) hp hd,
    h2, h3, ?_, reduced_bound t q hp.ne_zero h3⟩
  by_cases h : q ∈ model.old
  · have hi : q ∈ [5,11,61] := by
      change q ∈ [3,5,11,61] at h
      exact (List.mem_cons.mp h).resolve_left h3
    refine ⟨torsion q (oddIndex q t).val, Or.inr ⟨rfl,h⟩, ?_⟩
    have he : (oddIndex q t).val = 2 + (symbol q (t / q)).val := by
      unfold oddIndex
      split
      · rfl
      · contradiction
    rw [he]
    exact delete_old q hi (symbol q (t / q))
  · exact ⟨freshRows (freshIndex q t).val, Or.inl ⟨rfl,h⟩, delete_good (freshIndex q t)⟩

end TwistCompatibility.Genus2.Curves.CurveH

import TwistCompatibility.Genus2.Family.DecoupledData
import TwistCompatibility.Genus2.Family.Kummer
import Mathlib.Data.List.Prime

noncomputable section
namespace TwistCompatibility.Genus2.Curves.Fresh

def difference (E : Curve) (i : Fin 4) (j : Fin 5) : ℤ :=
  E.roots[i.val]! - E.roots[j.val]!

/-- The exponent six suffices for the four concrete models. -/
def Supported (E : Curve) : Prop :=
  E.roots.length = 5 ∧
  (∀ q ∈ 2 :: E.old, Nat.Prime q) ∧
  E.lead.natAbs ∣ (2 :: E.old).prod^6 ∧
  ∀ i : Fin 4, ∀ j : Fin 5, i.val ≠ j.val →
    (difference E i j).natAbs ∣ (2 :: E.old).prod^6

theorem support :
    Supported CurveD.model ∧ Supported CurveF.model ∧
    Supported CurveG.model ∧ Supported CurveF.Decoupled.extended := by
  unfold Supported
  decide +kernel

theorem unit_of_support {E : Curve} (hs : Supported E) {p n : ℕ}
    (hp : Nat.Prime p) (hn : p ∉ 2 :: E.old) (h : n ∣ (2 :: E.old).prod^6) :
    ¬p ∣ n :=
  fun hd => hn (mem_list_primes_of_dvd_prod hp.prime (fun q hq => (hs.2.1 q hq).prime)
    (hp.dvd_of_dvd_pow (hd.trans h)))

/-- Every nonzero difference gives a single valuation bit and one unit bit. -/
def unitBit (E : Curve) (p : ℕ) (d : ℤ) (i : Fin 4) (j : Fin 5) :=
  CurveH.symbol p (E.lead * (d/p) * difference E i j)

def cell (E : Curve) (p : ℕ) (d : ℤ) (i : Fin 4) (j : Fin 5) :=
  if i.val = j.val then 0 else 2 + (unitBit E p d i j).val

def images (E : Curve) (p : ℕ) (d : ℤ) :=
  List.ofFn fun i => CurveH.rootRow i (cell E p d)

theorem finite_code {E : Curve} (hs : Supported E) {d : ℤ} {p : ℕ}
    (hp : p.Prime) (hn : p ∉ 2 :: E.old) (hd : d.natAbs = p)
    (i : Fin 4) (j : Fin 5) (hij : i.val ≠ j.val) :
    SquareClass.FiniteCode p (E.lead * d * difference E i j) (cell E p d i j) := by
  have hd' : (p : ℤ) ∣ d := Int.natCast_dvd.mpr (hd.symm ▸ dvd_refl _)
  have hunit : (d / p).natAbs = 1 := by
    rw [Int.natAbs_ediv_of_dvd hd',Int.natAbs_natCast,hd,Nat.div_self hp.pos]
  have h2 : p ≠ 2 := fun h => hn (List.mem_cons.mpr (.inl h))
  refine ⟨1,E.lead * (d/p) * difference E i j,?_,?_,?_⟩
  · rw [pow_one,←mul_assoc,mul_left_comm (p:ℤ),Int.mul_ediv_cancel' hd']
  · simp only [Int.natAbs_mul,hp.dvd_mul,not_or,hunit]
    exact ⟨⟨unit_of_support hs hp hn hs.2.2.1,hp.not_dvd_one⟩,
      unit_of_support hs hp hn (hs.2.2.2 i j hij)⟩
  · simp [cell,hij,SquareClass.marker,SquareClass.unit,h2,unitBit]

/-- The valuation columns are exactly the four columns of the Weil matrix. -/
theorem valuation_row (i : Fin 4) (r : Fin 5 → Fin 2) :
    CurveH.rootRow i (fun _ j => if i.val = j.val then 0 else 2+(r j).val) >>> 4 =
      weil (1 <<< i.val) := by
  have he : r = ![r 0,r 1,r 2,r 3,r 4] := by funext j; fin_cases j <;> rfl
  have h (a b c d e : Fin 2) :
      CurveH.rootRow i (fun _ j => if i.val = j.val then 0
        else 2+(![a,b,c,d,e] j).val) >>> 4 = weil (1 <<< i.val) := by
    revert i a b c d e
    decide +kernel
  rw [he]
  exact h _ _ _ _ _

theorem valuation_matrix (E : Curve) (p : ℕ) (d : ℤ) :
    (images E p d).map (· >>> 4) = [14,13,11,7] := by
  rw [images,List.map_ofFn]
  have he : ((fun x => x >>> 4) ∘ fun i => CurveH.rootRow i (cell E p d)) =
      fun i : Fin 4 => weil (1 <<< i.val) := by
    funext i
    exact valuation_row i (unitBit E p d i)
  rw [he]
  decide +kernel

theorem transverse {E : Curve} (hs : Supported E) {d : ℤ}
    (hp : d.natAbs.Prime) (hn : d.natAbs ∉ 2 :: E.old) :
    (∀ i : Fin 4, ∀ j : Fin 5, i.val ≠ j.val →
      SquareClass.FiniteCode d.natAbs (E.lead * d * difference E i j) (cell E d.natAbs d i j)) ∧
    Function.Bijective (matrix 4 ((images E d.natAbs d).map (· >>> 4))).mulVecLin := by
  refine ⟨finite_code hs hp hn rfl, CurveH.valuation_bijective ?_⟩
  rw [CurveH.projectionOK, valuation_matrix]
  simp only [images,List.length_ofFn]
  decide +kernel

end TwistCompatibility.Genus2.Curves.Fresh

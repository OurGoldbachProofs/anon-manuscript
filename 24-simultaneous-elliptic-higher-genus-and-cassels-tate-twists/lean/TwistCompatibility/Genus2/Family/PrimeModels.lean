import TwistCompatibility.Genus2.Family.FreshLocal
import TwistCompatibility.Genus2.Family.DecoupledBound

noncomputable section
namespace TwistCompatibility.Genus2.Curves.SignedPrimes

open TwistCompatibility.Genus2.Curves.Pullback

def digits (k : Key) : List ℕ :=
  [k.1.val,k.2.1.val,k.2.2.1.val,k.2.2.2.1.val,k.2.2.2.2.val]

def address (ps : List ℕ) (z : ℕ) := (places ps).map (binaryKey ps z)

theorem lookup (k : Key) :
    address [3,23,47] (index k) = digits k ∧
    address [3,7,31] (index k) = digits k := by
  revert k
  decide +kernel

theorem lookup_four (k : Key) (i : Fin 2) :
    address [3,7,31,193] (index k + 64*i.val) = digits k ++ [i.val] := by
  revert k i
  decide +kernel

theorem symbol_eq {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    {d : ℤ} (hd : d.natAbs.Prime) (hn : d.natAbs ≠ p) :
    scalar p d = (CurveH.symbol p d).val := by
  have hu : ¬ p ∣ d.natAbs :=
    fun h => hn (((Nat.dvd_prime hd).mp h).resolve_left hp.ne_one).symm
  rw [Fresh.unit_code hp hu,SquareClass.unit,ite_eq_right h2]

theorem digits_eq {a b : ℕ} (ha : a.Prime) (ha' : a ≠ 2)
    (hb : b.Prime) (hb' : b ≠ 2)
    {d : ℤ} (hd : d.natAbs.Prime) (hn : d.natAbs ∉ [2,3,a,b]) :
    digits (signature a b d) = (places [3,a,b]).map (fun p => scalar p d) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
  have h2 : ¬ 2 ∣ d.natAbs :=
    fun h => hn.1 (((Nat.dvd_prime hd).mp h).resolve_left (by decide)).symm
  simp only [places,List.map_cons,List.map_nil,
    Fresh.unit_code (by decide : Nat.Prime 2) h2,
    symbol_eq (by decide : Nat.Prime 3) (by decide) hd hn.2.1,
    symbol_eq ha ha' hd hn.2.2.1, symbol_eq hb hb' hd hn.2.2.2]
  by_cases hs : d < 0 <;>
    simp [digits,signature,CurveH.realIndex,CurveH.twoIndex,SquareClass.unit,
      show scalar 0 d = (if d < 0 then 1 else 0) from rfl,hs]

theorem row_eq (E : Curve) (l : List Chart) (d : ℤ) (z : ℕ)
    (he : address E.active z = (places E.active).map (fun p => scalar p d)) :
    binaryRows E l z = rows E.active l (fun p => scalar p d) := by
  change rows E.active l (binaryKey E.active z) = _
  rw [rows,rows,List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro p hp
  rw [List.map_inj_left.mp he p hp]

/-- At a fresh prime the valuation projection is invertible on the four root
images. The retained equations use the signed prime itself at every old place. -/
def Deleted (E : Curve) (l : List Chart) (f : ℤ → ℕ) (d : ℤ) : Prop :=
  Function.Bijective (matrix 4
    ((AddedPlace.roots E d d.natAbs).rows.map (· >>> 4))).mulVecLin ∧
  QuotientKernel E.active l (fun p => scalar p d) (rows E.active l (fun p => scalar p d)) ∧
  f d = nullity (4*(E.active.length+2)) (rows E.active l (fun p => scalar p d))

theorem retained {E : Curve} {l : List Chart} {z : ℕ} {d : ℤ}
    (hm : ExactModel E l)
    (he : address E.active z = (places E.active).map (fun p => scalar p d)) :
    QuotientKernel E.active l (fun p => scalar p d) (rows E.active l (fun p => scalar p d)) := by
  have h := hm.1 z
  rw [row_eq E l d z he] at h
  intro x
  rw [h x]
  exact forall_congr' fun p => forall_congr' fun hp => by rw [List.map_inj_left.mp he p hp]

theorem three {E : Curve} {l : List Chart} {key : ℤ → Key} {d : ℤ}
    (hs : Fresh.Supported E) (hm : ExactModel E l) (hlen : E.active.length = 3)
    (hp : d.natAbs.Prime) (hn : d.natAbs ∉ 2 :: E.old)
    (he : address E.active (index (key d)) = (places E.active).map (fun p => scalar p d)) :
    Deleted E l (value E l key) d := by
  refine ⟨Fresh.valuation_bijective hs hp hn,retained hm he,?_⟩
  rw [fresh_value _ _ _ hp hn, reduced, hlen, row_eq E l d _ he]

theorem D {d : ℤ} (hp : d.natAbs.Prime) (hn : d.natAbs ∉ 2 :: CurveD.model.old) :
    Deleted CurveD.model CurveD.charts CurveD.sAlg d :=
  three Fresh.support.1 models.2.2.1 rfl hp hn
    ((lookup _).1.trans (digits_eq (a := 23) (b := 47) (by decide) (by decide)
      (by decide) (by decide) hp hn))

theorem F {d : ℤ} (hp : d.natAbs.Prime) (hn : d.natAbs ∉ 2 :: CurveF.model.old) :
    Deleted CurveF.model CurveF.charts CurveF.sAlg d :=
  three Fresh.support.2.1 models.2.2.2 rfl hp hn
    ((lookup _).2.trans (digits_eq (a := 7) (b := 31) (by decide) (by decide)
      (by decide) (by decide) hp hn))

theorem G {d : ℤ} (hp : d.natAbs.Prime) (hn : d.natAbs ∉ 2 :: CurveG.model.old) :
    Deleted CurveG.model CurveG.charts CurveG.sAlg d :=
  three Fresh.support.2.2.1 models.2.1 rfl hp hn
    ((lookup _).1.trans (digits_eq (a := 23) (b := 47) (by decide) (by decide)
      (by decide) (by decide) hp hn))

open CurveF.Decoupled in
theorem fourth {d : ℤ} (hp : d.natAbs.Prime) (hn : d.natAbs ∉ 2 :: extended.old) :
    Deleted extended table sAlg d := by
  have ho : d.natAbs ∉ [2,3,7,31] := fun h => hn (List.mem_append_left [193] h)
  have hx : d.natAbs ≠ 193 := fun h => hn (h ▸ (by decide : 193 ∈ 2 :: extended.old))
  have he : address extended.active (position (oldIndex (CurveF.newKey d)) (CurveH.symbol 193 d)) =
      (places extended.active).map (fun p => scalar p d) := by
    apply (lookup_four (signature 7 31 d) (CurveH.symbol 193 d)).trans
    rw [digits_eq (by decide) (by decide) (by decide) (by decide) hp ho,
      ←symbol_eq prime (by decide) hp hx]
    rfl
  refine ⟨Fresh.valuation_bijective Fresh.support.2.2.2 hp hn,
    retained CurveF.Decoupled.exact_model he,?_⟩
  rw [prime_value hp,ite_eq_right hn,updated,row_eq extended table d _ he]
  rfl


/-- The order is +2, −2, then +p, −p at each odd prime of the model. -/
def exceptionalValues (E : Curve) (f : ℤ → ℕ) :=
  (2 :: E.old).flatMap fun (p : ℕ) => [f p, f (-(p:ℤ))]

theorem exceptional_eq {E : Curve} (hs : Fresh.Supported E) (l : List Chart)
    (f : ℤ → ℕ) (hf : ∀ d : ℤ, d.natAbs.Prime → d.natAbs ∈ 2 :: E.old →
      f d = unreduced E l d - 4) :
    exceptionalValues E f = oldList E l := by
  rw [exceptionalValues, oldList, List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro p hp
  have ht := hs.2.1 p hp
  rw [hf p (by simpa) (by simpa using hp), hf (- (p:ℤ)) (by simpa) (by simpa using hp)]

theorem old_signed {E : Curve} (hs : Fresh.Supported E) (l : List Chart) (key : ℤ → Key) :
    exceptionalValues E (value E l key) = oldList E l := by
  apply exceptional_eq hs
  intro d hp he
  rw [prime_eq _ _ _ hp,signed,ite_eq_left he]

theorem all_exceptional :
    exceptionalValues CurveD.model CurveD.sAlg = [2,2,3,3,5,5,4,4] ∧
    exceptionalValues CurveF.model CurveF.sAlg = [3,4,4,3,4,2,3,2] ∧
    exceptionalValues CurveG.model CurveG.sAlg = [4,4,4,4,3,3,2,2] ∧
    exceptionalValues CurveF.Decoupled.extended CurveF.Decoupled.sAlg =
      [7,8,8,7,8,6,7,6,4,4] := by
  refine ⟨(old_signed Fresh.support.1 _ CurveD.newKey).trans CurveD.descent.old,
    (old_signed Fresh.support.2.1 _ CurveF.newKey).trans CurveF.descent.old,
    (old_signed Fresh.support.2.2.1 _ CurveG.newKey).trans CurveG.descent.old,
    Eq.trans ?_ CurveF.Decoupled.exceptional⟩
  apply exceptional_eq Fresh.support.2.2.2
  intro d hp he
  rw [CurveF.Decoupled.prime_value hp,ite_eq_left he]

def attainedValues (f : ℤ → ℕ) := {n : ℕ | ∃ d : ℤ, d.natAbs.Prime ∧ f d = n}

theorem sharp {E : Curve} {l : List Chart} {v exc : List ℕ} {key : ℤ → Key} {L : List ℤ}
    (hc : Realized E key (value E l key) v L)
    (hm : 2 ∈ v) (h : DescentResult E l v exc) (hs : exc.all (· ≥ 2) = true) :
    IsLeast (attainedValues (value E l key)) 2 := by
  constructor
  · rw [←hc.2.2] at hm
    obtain ⟨d,hd,he⟩ := List.mem_map.mp hm
    exact ⟨d,(hc.1 d hd).1,he⟩
  · rintro _ ⟨d,hp,rfl⟩
    exact bound h hs key hp

theorem minima :
    IsLeast (attainedValues CurveD.sAlg) 2 ∧
    IsLeast (attainedValues CurveF.sAlg) 2 ∧
    IsLeast (attainedValues CurveG.sAlg) 2 ∧
    IsLeast (attainedValues CurveF.Decoupled.sAlg) 2 := by
  refine ⟨sharp all_classes.1 CurveD.distribution.2.1 CurveD.descent (by decide),
    sharp all_classes.2.1 CurveF.distribution.2.1 CurveF.descent (by decide),
    sharp all_classes.2.2 CurveG.distribution.2.1 CurveG.descent (by decide),
    ⟨5,by decide,CurveF.Decoupled.attained⟩,?_⟩
  rintro _ ⟨d,hp,rfl⟩
  exact CurveF.Decoupled.signed_prime hp

end TwistCompatibility.Genus2.Curves.SignedPrimes

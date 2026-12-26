import TwistCompatibility.Elliptic.GlobalPlaces.Twists
import TwistCompatibility.Elliptic.GlobalPlaces.Infinity

noncomputable section
namespace TwistCompatibility.Elliptic.GlobalPlaces
open Descent
open TwistCompatibility.Genus2.Curves (bits)

abbrev Pair := ℤ × ℤ
def Regular (x : Pair) : Prop := x.1 ≠ 0 ∧ x.2 ≠ 0

def localPair (p : ℕ) [Fact p.Prime] (x : Pair) :=
  reading p x.1 + radix p * reading p x.2

def column (a : ℤ) (i : ℕ) : Pair := if i = 0 then (a,1) else (1,a)

def basis (c : Curve) (i : Fin (dim c)) := column ((src c)[i.val/2]?.getD 0) (i.val%2)

/-- Two integer representatives, using each old source in a separate coordinate. -/
def input (c : Curve) (v : Fin (dim c) → F) : Pair :=
  ∏ i, basis c i ^ (v i).val

def AdditiveOnPairs (g : Pair → F) :=
  ∀ x y, Regular x → Regular y → g (x*y) = g x + g y

variable {p : ℕ} [Fact p.Prime] {c : Curve} {h k : ℤ} {w : ℕ}

theorem source_read : ∀ c ∈ examples, ∀ p ∈ 2 :: c.ps, ∀ x ∈ src c, sc p x < radix p := by
  decide +kernel

theorem basis_index (c : Curve) (i : Fin (dim c)) : i.val/2 < (src c).length := by
  have hi := i.isLt
  simp [src]
  unfold dim at hi
  omega

theorem basis_regular (hc : c ∈ examples) (i : Fin (dim c)) : Regular (basis c i) := by
  have hn := (sc_sound (source_read c hc 2 List.mem_cons_self _ (List.getElem_mem
    (basis_index c i)))).1
  rw [basis,List.getElem?_eq_getElem (basis_index c i),Option.getD_some,column]
  split <;> simp [Regular,hn]

theorem input_regular (hc : c ∈ examples) (v : Fin (dim c) → F) : Regular (input c v) := by
  simp only [input,Regular,Prod.fst_prod,Prod.snd_prod]
  exact ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (basis_regular hc i).1),
    Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (basis_regular hc i).2)⟩

theorem eval_input (hc : c ∈ examples) (v : Fin (dim c) → F) {g : Pair → F}
    (ha : AdditiveOnPairs g) :
    g (input c v) = (fun i => g (basis c i)) ⬝ᵥ v := by
  have h1 : Regular 1 := ⟨one_ne_zero,one_ne_zero⟩
  have he := ha 1 1 h1 h1
  rw [mul_one,CharTwo.add_self_eq_zero] at he
  suffices ∀ S : Finset (Fin (dim c)), Regular (∏ i ∈ S, basis c i ^ (v i).val) ∧
      g (∏ i ∈ S, basis c i ^ (v i).val) = ∑ i ∈ S, g (basis c i) * v i from
    (this Finset.univ).2
  intro S
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty,Finset.sum_empty]; exact ⟨h1,he⟩
  | @insert i S hi ih =>
    have hm : Regular (basis c i ^ (v i).val) ∧
        g (basis c i ^ (v i).val) = g (basis c i) * v i := by
      rcases (by decide : ∀ u : F, u = 0 ∨ u = 1) (v i) with hv|hv
      · simp [hv,he,h1]
      simp [hv,show (1:F).val = 1 by rfl,basis_regular hc]
    rw [Finset.prod_insert hi,Finset.sum_insert hi,ha _ _ hm.1 ih.1,hm.2,ih.2]
    exact ⟨⟨mul_ne_zero hm.1.1 ih.1.1,mul_ne_zero hm.1.2 ih.1.2⟩,rfl⟩

def functional (p : ℕ) [Fact p.Prime] (w : ℕ) (x : Pair) : F :=
  ↑(cross p (localPair p x) w)

theorem localPair_odd (hp : p ≠ 2) (x : Pair) :
    localPair p x = packOdd (Odd.cl (x.1 : ℚ_[p])) (Odd.cl (x.2 : ℚ_[p])) := by
  simp only [localPair,reading,radix,hp,beq_iff_eq,↓reduceIte,packOdd]

theorem localPair_two (x : Pair) :
    localPair 2 x = DyadicPadic.pack (DyadicPadic.cl2 x.1) (DyadicPadic.cl2 x.2) := rfl

theorem functional_val (hw : w ∈ localImage p h k) (x : Pair) :
    (functional p w x).val = cross p (localPair p x) w := by
  unfold localImage at hw
  by_cases hp : p = 2
  · subst p
    rw [ite_eq_left rfl] at hw
    obtain ⟨P,rfl⟩ := hw
    rw [functional,packedTwo,localPair_two,two_cross,ZMod.natCast_zmod_val]
  rw [ite_eq_right hp] at hw
  obtain ⟨P,rfl⟩ := hw
  rw [functional,packedOdd,localPair_odd hp,odd_cross hp,ZMod.natCast_zmod_val]

theorem functional_add (hw : w ∈ localImage p h k) : AdditiveOnPairs (functional p w) := by
  intro x y hx hy
  unfold localImage at hw
  by_cases hp : p = 2
  · subst p
    rw [ite_eq_left rfl] at hw
    obtain ⟨P,rfl⟩ := hw
    simp only [functional,packedTwo,localPair_two,two_cross,ZMod.natCast_zmod_val,
      Prod.fst_mul,Prod.snd_mul,Int.cast_mul,
      DyadicPadic.cl_mul (Int.cast_ne_zero.mpr hx.1) (Int.cast_ne_zero.mpr hy.1),
      DyadicPadic.cl_mul (Int.cast_ne_zero.mpr hx.2) (Int.cast_ne_zero.mpr hy.2),
      DyadicPadic.cross,DyadicPadic.hilbert2,Prod.fst_add,Prod.snd_add]
    ring
  rw [ite_eq_right hp] at hw
  obtain ⟨P,rfl⟩ := hw
  simp only [functional,packedOdd,localPair_odd hp,odd_cross hp,ZMod.natCast_zmod_val,
    Prod.fst_mul,Prod.snd_mul,Int.cast_mul,
    Odd.cl_mul (Int.cast_ne_zero.mpr hx.1) (Int.cast_ne_zero.mpr hy.1),
    Odd.cl_mul (Int.cast_ne_zero.mpr hx.2) (Int.cast_ne_zero.mpr hy.2)]
  simp [Odd.columns,Restoration.hilbert,Upstream.Graph.pair]
  ring

theorem reading_one (p : ℕ) [Fact p.Prime] : reading p 1 = 0 := by
  unfold reading
  split
  · rw [Int.cast_one,DyadicPadic.cl_square one_ne_zero IsSquare.one]
    rfl
  rw [Int.cast_one,Odd.cl_square one_ne_zero IsSquare.one]
  rfl

def projection (p w : ℕ) (xs : List ℤ) := xs.foldr (fun a y =>
  let z := sc p a
  cross p z w + 2*cross p (radix p*z) w + 4*y) 0

theorem digit_bit (a b i : ℕ) (ha : a < 2) (hb : b < 2) (hi : i < 2) :
    (if (a+2*b).testBit i then (1:F) else 0) = if i = 0 then ↑a else ↑b := by
  interval_cases a <;> interval_cases b <;> interval_cases i <;> decide

theorem projection_bit (hw : w ∈ localImage p h k) (xs : List ℤ)
    (hs : ∀ a ∈ xs, sc p a < radix p) (j i : ℕ) (hj : j < xs.length) (hi : i < 2) :
    (if (projection p w xs).testBit (2*j+i) then (1:F) else 0) =
      functional p w (column xs[j] i) := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons a xs ih =>
    have hh := (sc_sound (hs a List.mem_cons_self)).2
    have hu : cross p (sc p a) w < 2 := by
      have t := ZMod.val_lt (functional p w (a,1))
      rwa [functional_val hw,localPair,hh,reading_one,mul_zero,add_zero] at t
    have hv : cross p (radix p * sc p a) w < 2 := by
      have t := ZMod.val_lt (functional p w (1,a))
      rwa [functional_val hw,localPair,hh,reading_one,zero_add] at t
    have hr : cross p (sc p a) w + 2*cross p (radix p * sc p a) w < 2^2 := by omega
    rw [projection,List.foldr_cons,add_comm,Nat.testBit_two_pow_mul_add _ hr]
    cases j with
    | zero =>
      rw [mul_zero,zero_add,ite_eq_left hi,digit_bit _ _ _ hu hv hi,List.getElem_cons_zero,column]
      split <;> simp [functional,localPair,hh,reading_one]
    | succ j =>
      rw [ite_eq_right (by omega : ¬2*(j+1)+i<2),show 2*(j+1)+i-2=2*j+i by omega,List.getElem_cons_succ]
      exact ih (fun a ha => hs _ (List.mem_cons_of_mem _ ha)) _ (by simpa using hj)

theorem project_apply (hc : c ∈ examples) (hp : p ∈ 2 :: c.ps) (hw : w ∈ localImage p h k)
    (v : Fin (dim c) → F) :
    bits (dim c) (project c p w) ⬝ᵥ v = functional p w (input c v) := by
  rw [eval_input hc v (functional_add hw)]
  congr 1
  funext i
  rw [basis,List.getElem?_eq_getElem (basis_index c i),Option.getD_some,
    ← projection_bit hw _ (source_read _ hc _ hp) _ _ (basis_index c i)
      (Nat.mod_lt i.val (by decide)),Nat.div_add_mod]
  rfl

end TwistCompatibility.Elliptic.GlobalPlaces

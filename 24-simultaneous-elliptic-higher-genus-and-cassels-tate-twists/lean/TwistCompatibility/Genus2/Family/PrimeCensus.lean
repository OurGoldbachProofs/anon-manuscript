import TwistCompatibility.Genus2.Family.SignedPrimes

namespace TwistCompatibility.Genus2.Curves.SignedPrimes

/-- Signed primes in index order. D and G have identical support. -/
def shared : List ℤ :=
  [601,-359,307,-5,277,-11,271,-113,353,-199,59,-109,101,-19,71,-313,
   97,-167,283,-29,37,-179,7,-41,17,-31,83,-13,53,-139,191,-73,
   73,-191,139,-53,13,-83,31,-17,41,-7,179,-37,29,-283,167,-97,
   313,-71,19,-101,109,-59,199,-353,113,-271,11,-277,5,-307,359,-601]

def single : List ℤ :=
  [193,-167,67,-269,109,-83,751,-17,113,-199,107,-13,149,-139,71,-73,
   97,-23,19,-29,157,-11,103,-137,41,-79,59,-37,5,-43,47,-337,
   337,-47,43,-5,37,-59,79,-41,137,-103,11,-157,29,-19,23,-97,
   73,-71,139,-149,13,-107,199,-113,17,-751,83,-109,269,-67,167,-193]

def code (a b : ℕ) (d : ℤ) :=
  (CurveH.realIndex d).val + 2*(CurveH.twoIndex d).val +
    8*unitCode 3 d + 16*unitCode a d + 32*unitCode b d

def realizes (a b : ℕ) (l : List ℤ) : Bool :=
  (l.all fun d => decide d.natAbs.Prime && decide (d.natAbs ∉ [2,3,a,b])) &&
    l.map (code a b) == List.range 64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem labels : realizes 23 47 shared = true ∧ realizes 7 31 single = true := by
  decide +kernel

theorem unit_eq {p : ℕ} (hp : p.Prime) (hne : p ≠ 2) {d : ℤ}
    (hd : d.natAbs.Prime) (h : d.natAbs ≠ p) :
    unitCode p d = (CurveH.symbol p d).val := by
  have hn : ¬ p ∣ d.natAbs :=
    fun h' => h (((Nat.dvd_prime hd).mp h').resolve_left hp.ne_one).symm
  rw [SquareClass.euler hp hn,SquareClass.unit,ite_eq_right hne]

def Realized (E : Curve) (key : ℤ → Key) (f : ℤ → ℕ) (v : List ℕ) (l : List ℤ) : Prop :=
  (∀ d ∈ l, d.natAbs.Prime ∧ d.natAbs ∉ 2 :: E.old) ∧
  l.map (index ∘ key) = List.range 64 ∧ l.map f = v

theorem realize {E : Curve} {l : List Chart} {v exc : List ℕ}
    (h : DescentResult E l v exc)
    {a b : ℕ} {L : List ℤ} (ha : a.Prime) (ha' : a ≠ 2)
    (hb : b.Prime) (hb' : b ≠ 2) (ho : E.old = [3,a,b]) (hc : realizes a b L = true) :
    Realized E (signature a b) (value E l (signature a b)) v L := by
  simp only [realizes, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hc
  have ht (d : ℤ) (hd : d ∈ L) : d.natAbs.Prime ∧ d.natAbs ∉ 2 :: E.old := by
    rw [ho]
    exact hc.1 d hd
  have hk : L.map (index ∘ signature a b) = List.range 64 := by
    rw [← hc.2]
    apply List.map_congr_left
    intro d hd
    obtain ⟨hp,hn⟩ := hc.1 d hd
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
    rw [code,unit_eq (by decide : Nat.Prime 3) (by decide) hp hn.2.1,
      unit_eq ha ha' hp hn.2.2.1,unit_eq hb hb' hp hn.2.2.2]
    rfl
  refine ⟨ht,hk,?_⟩
  rw [←h.ranks, ←hk,List.map_map]
  exact List.map_congr_left fun d hd => fresh_value E l _ (ht d hd).1 (ht d hd).2

theorem all_classes :
    Realized CurveD.model CurveD.newKey CurveD.sAlg CurveD.values shared ∧
    Realized CurveF.model CurveF.newKey CurveF.sAlg CurveF.values single ∧
    Realized CurveG.model CurveG.newKey CurveG.sAlg CurveG.values shared :=
  ⟨realize CurveD.descent (by decide) (by decide) (by decide) (by decide) rfl labels.1,
    realize CurveF.descent (by decide) (by decide) (by decide) (by decide) rfl labels.2,
    realize CurveG.descent (by decide) (by decide) (by decide) (by decide) rfl labels.1⟩

theorem distributions :
    ([2,4,6,8].map fun k => (shared.map CurveD.sAlg).count k) = [28,22,12,2] ∧
    ([2,4,6,8].map fun k => (single.map CurveF.sAlg).count k) = [24,28,10,2] ∧
    ([2,3,4,5,7].map fun k => (shared.map CurveG.sAlg).count k) = [24,18,8,12,2] := by
  rw [all_classes.1.2.2, all_classes.2.1.2.2, all_classes.2.2.2.2]
  decide +kernel

end TwistCompatibility.Genus2.Curves.SignedPrimes

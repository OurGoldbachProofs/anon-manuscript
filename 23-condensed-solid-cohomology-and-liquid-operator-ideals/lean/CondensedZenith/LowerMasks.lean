import CondensedZenith.LowerInteger

/-! Finite axis masks with integer coordinates. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedZenith.Anisotropic
open CondensedFrontier.Lower
open Finset
open scoped Classical

abbrev Masks := I → Bool → Finset Code

def standard (u : Code) :=
  (∃ i, digit u i ≠ 0) ∧ ∀ i, (∀ j < i, digit u j = 0) → 0 ≤ digit u i

def originals : Masks := fun _ _ => univ.filter standard

def gateValue (g : Gate) (u : Code) : ℤ :=
  if g.signed then digit u g.i * digit u g.j else |digit u g.i| - |digit u g.j|

def narrow (M : Masks) (g : Gate) (west : Bool) : Masks := fun k b =>
  (M k b).filter fun u => k = g.term → b = g.side →
    if west then 0 ≤ gateValue g u else gateValue g u ≤ 0

def follows (R : Region) (M : Masks) :=
  ∀ k b u, u ∈ M k b ↔ standard u ∧ admitted (R k b) (decode u)

def turn (b : Bool) (u : Code) (i : I) : ℤ := if b then -digit u i else digit u i
def breaks (A : Finset Code) (u : Code) :=
  ∃ v ∈ A, ∃ w ∈ A, ∃ b c : Bool,
    ∀ i, (digit v i = 0 ∨ digit w i = 0) ∧ digit u i = turn b v i + turn c w i

def maskTests (M : Masks) (a : Form) := ∀ k, ∀ u ∈ M k false, ∀ v ∈ M k true,
  ¬ breaks (M k false) u → ¬ breaks (M k true) v →
  |amplitude a k u v| * 87691^4 ≤ a.coeff k * (baseCost u * baseCost v)

lemma triangularCode (u : Code) : trinary (decode u) := by
  intro i
  unfold decode digit
  generalize u i = v
  fin_cases v <;> norm_num

lemma originalsSpec : follows whole originals := by
  intro k b u
  rw [originals,mem_filter,and_iff_right (mem_univ _),and_iff_left]
  exact Or.inl (triangularCode _)

lemma gateDecode (g : Gate) (u : Code) :
    compareAt g (decode u) = (gateValue g u : ℝ) := by
  simp [compareAt,decode,gateValue]

lemma gateReverse (g : Gate) (x : Vec) : compareAt g (-x) = compareAt g x := by
  simp [compareAt]

theorem narrowSpec {R : Region} {M : Masks} (h : follows R M) (g : Gate) (b : Bool) :
    follows (restrict R g b) (narrow M g b) := by
  intro i c u
  rw [narrow,mem_filter,h]
  simp only [admitted,restrict,gateReverse,gateDecode]
  cases b <;> simp <;> tauto

lemma standardSpec (u : Code) : standard u ↔ decode u ≠ 0 ∧ firstPositive (decode u) := by
  simp only [standard,firstPositive,Ne,funext_iff,Pi.zero_apply,decode]
  push Not
  simp

lemma turnDecode (b : Bool) (u : Code) :
    (fun i => (turn b u i : ℝ)) = if b then -decode u else decode u := by
  funext i
  cases b <;> simp [turn,decode]

lemma breaksSpec {S : Vec → Prop} {A : Finset Code}
    (h : ∀ v ∈ A, standard v ∧ admitted S (decode v)) {u : Code} (hb : breaks A u) :
    partitioned S (decode u) := by
  obtain ⟨v,hv,w,hw,b,c,hh⟩ := hb
  have flip (a : Code) (ha : a ∈ A) (d : Bool) :
      (fun i => (turn d a i : ℝ)) ≠ 0 ∧ admitted S (fun i => (turn d a i : ℝ)) := by
    obtain ⟨hs,hs'⟩ := h a ha
    have hn := ((standardSpec a).mp hs).1
    rw [turnDecode]
    cases d
    · exact ⟨hn,hs'⟩
    exact ⟨neg_ne_zero.mpr hn,by simpa [admitted,or_comm] using hs'⟩
  obtain ⟨ha,ha'⟩ := flip v hv b
  obtain ⟨he,he'⟩ := flip w hw c
  refine ⟨_,_,ha,he,ha',he',?_,?_⟩
  · intro i
    rcases (hh i).1 with hn|hn
    · left; simp [turn,hn]
    right; simp [turn,hn]
  funext i
  simp [decode,(hh i).2]

lemma maskSpec {R : Region} {M : Masks} (h : follows R M)
    {u : Code} {k : I} {b : Bool} (hu : atomRay (R k b) (decode u)) :
    u ∈ M k b ∧ ¬ breaks (M k b) u :=
  ⟨(h k b u).mpr ⟨(standardSpec _).mpr ⟨hu.1,hu.2.1⟩,hu.2.2.1⟩,
    fun hp => hu.2.2.2 (breaksSpec (fun v => (h k b v).mp) hp)⟩

theorem maskSound {R : Region} {M : Masks} (h : follows R M)
    {a : Form} (ha : maskTests M a) : codeTests R a := by
  intro k u v hu hv
  obtain ⟨hx,hx'⟩ := maskSpec h hu
  obtain ⟨hy,hy'⟩ := maskSpec h hv
  exact ha k u hx v hy hx' hy'

end CondensedZenith.Anisotropic

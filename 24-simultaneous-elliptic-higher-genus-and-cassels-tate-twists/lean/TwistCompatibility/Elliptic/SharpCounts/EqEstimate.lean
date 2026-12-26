import TwistCompatibility.Elliptic.SharpCounts.EqSlice

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TwistCompatibility.Elliptic.SharpCounts
open Matrix Module Finset
open scoped Classical
open TwistCompatibility.Upstream.Frequency
open Boundary.EqNine
variable {K : Type} [Field K] {n : ℕ}

variable {m g l d a b k : ℕ} [CharP K 2]
local notation "q" => Fintype.card K

def form (P : Problem K a b n k) (C : Coordinates K n b m g l)
    (f h : Col K l) (u v : Col K g) : Form K n m g l where
  A := P.system C f h u v
  r j := coef P.D (P.lower (C.e (.inr j))) 0
  s j := coef P.D (P.lower (C.e (.inr j))) 1
  affine x y := by
    ext i
    simp [Problem.system,Problem.topX,mulVec_add,sqpart,mul_add,add_pow_char]
    ring
  lower x y j := by
    simp [Problem.system,Coordinates.free,Problem.lowerX,Problem.lowerY,Problem.Bf,
      add_pow_char,mul_add,mulVec,dotProduct]
    ring

namespace Form
variable (D : Form K n m g l) (S : Slice K n d) (E : Axis K)

abbrev Candidates :=
  Σ t : Col K m, {z : Col K d × Col K d // D.restrict S E t z.1 z.2 = 0}

def decode (r : D.Candidates S E) : Args K n m :=
  let x := S.x₀ + S.a E r.2.val.1 r.2.val.2
  let y := S.y₀ + S.b E r.2.val.1 r.2.val.2
  (x,y,D.u r.1 x y,D.v r.1 x y)

theorem covers (hs : ∀ x y, D.A.Y *ᵥ x = D.A.cx → D.A.Y *ᵥ y = D.A.cy →
      ∃ u v, x = S.x₀ + S.Z *ᵥ u ∧ y = S.y₀ + S.Z *ᵥ v)
    (z : Args K n m) (hz : D.A.good z) : ∃ r, D.decode S E r = z := by
  obtain ⟨x,y,u,v⟩ := z
  obtain ⟨t,rfl,rfl⟩ := D.straight hz
  obtain ⟨w,s,rfl,rfl⟩ := hs x y hz.1.1 hz.1.2.1
  obtain ⟨x,y,hx,hy⟩ := S.onto E w s
  rw [hx,hy] at hz ⊢
  exact ⟨⟨t,⟨(x,y),funext fun i => congrFun hz.2.1 (S.i i)⟩⟩,rfl⟩

variable [Fintype K]

theorem size (he : Aligned E D.r D.s d) (hd : d ≤ 3) :
    Fintype.card (D.Candidates S E) ≤ 2^d * q^(m+d) := by
  unfold Candidates
  rw [Fintype.card_sigma]
  have hb (t : Col K m) := bound_free (D.shape S E t he) hd
  simp only [Nat.card_eq_fintype_card] at hb
  apply (sum_le_sum fun t _ => hb t).trans
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,smul_eq_mul,pow_add,mul_left_comm]

/-- The lower-row parameters cost just one power of the field size per
free lower row. -/
theorem short (h : n+m-g ≤ 3) :
    Nat.card {z // D.A.good z} ≤ 2^(n-g) * q^(n+m-g) := by
  by_cases ne : ∃ z, D.A.good z
  · obtain ⟨⟨x,y,u,v⟩,hz⟩ := ne
    obtain ⟨d,hn,S,hs⟩ := slicing D.A.Y D.A.independent x y
    obtain ⟨E,he⟩ := axis D.r D.s (d := d) (by omega)
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype,
      show n-g=d by omega,show n+m-g=m+d by omega]
    refine (card_le_card_of_surjOn (s := univ) (D.decode S E) ?_).trans ?_
    · intro z ht
      have h₁ : D.A.Y *ᵥ x = D.A.cx := hz.1.1
      have h₂ : D.A.Y *ᵥ y = D.A.cy := hz.1.2.1
      rw [h₁,h₂] at hs
      obtain ⟨r,hr⟩ := D.covers S E hs z (mem_filter.mp ht).2
      exact ⟨r,mem_univ _,hr⟩
    rw [card_univ]
    exact D.size S E he (by omega)
  simp only [not_exists] at ne
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp [ne]

end Form

theorem short_problem [Fintype K] (P : Problem K a b n k) (h : n+b-P.outputRank ≤ 3) :
    Nat.card {z // P.solutions z} ≤ 2^(n+b-P.outputRank) * q^(n+b-P.outputRank) := by
  by_cases h₀ : (∃ x u, P.U *ᵥ x + P.W *ᵥ u = P.cx) ∧ (∃ y v, P.U *ᵥ y + P.W *ᵥ v = P.cy)
  · obtain ⟨m,g,C,hm,hr,eq⟩ := output_rank P.U P.W
    obtain ⟨d,f,hf⟩ := eq P.cx h₀.1
    obtain ⟨e,t,ht⟩ := eq P.cy h₀.2
    have er : P.outputRank = g+P.W.rank := hr
    rw [Nat.card_congr (P.equivalence C f t d e hf ht),show n+b-P.outputRank = n+m-g by omega]
    exact ((form P C f t d e).short (by omega)).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
  have hem : IsEmpty {z // P.solutions z} := by
    constructor
    rintro ⟨⟨x,y,u,v⟩,hx,hy,_⟩
    exact h₀ ⟨⟨x,u,hx⟩,⟨y,v,hy⟩⟩
  simp

end TwistCompatibility.Elliptic.SharpCounts

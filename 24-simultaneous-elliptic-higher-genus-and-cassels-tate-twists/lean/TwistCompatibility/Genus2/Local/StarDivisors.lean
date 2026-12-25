import TwistCompatibility.Genus2.Local.StarDistances

noncomputable section
namespace TwistCompatibility.Genus2.Local.Star

open Module LinearMap Family
local notation "𝔹" => ZMod 2

variable {I : Pairs} {n : Fin 3 → ℕ} {c : RootData} {a : 𝔹}

namespace Point

/-- Multiplicities only matter modulo two. -/
def degree (L : List (Point I n c a)) : 𝔹 := (L.map (fun P => (P.e : 𝔹) * P.f)).sum

theorem total_weight (L : List (Point I n c a)) : ∑ k, (L.map signs).sum k = degree L * a := by
  induction L with
  | nil => simp [degree]
  | cons P L ih =>
    simp only [List.map_cons,List.sum_cons,Pi.add_apply,Finset.sum_add_distrib,sign_weight,ih]
    simp [degree,add_mul]

theorem total_supported (L : List (Point I n c a)) : (L.map coeff).sum ∈ supported I := by
  induction L with
  | nil => exact (supported I).zero_mem
  | cons P L ih =>
    rw [List.map_cons,List.sum_cons]
    exact (supported I).add_mem P.coeff_supported ih

theorem total_valuation (L : List (Point I n c a)) :
    cut (L.map valWord).sum = combine (L.map coeff).sum := by
  induction L with
  | nil => simp
  | cons P L ih => simp [map_add,P.valuation,ih]

theorem total_transfer (L : List (Point I n c a)) (hn : ∀ i ∈ I, 0 < n i)
    {i : Fin 3} (hi : i ∈ I) :
    (splitting c a i = 0 → (L.map signs).sum (left i) + (L.map signs).sum (right i) = 0) ∧
    (splitting c a i = 1 → (L.map coeff).sum i =
      (n i : 𝔹) * ((L.map signs).sum (left i) + (L.map signs).sum (right i))) := by
  induction L with
  | nil => simp
  | cons P L ih =>
    simp only [List.map_cons,List.sum_cons,Pi.add_apply]
    have h := P.transferred hn hi
    constructor
    · intro hz
      rw [add_add_add_comm,h.1 hz,ih.1 hz,zero_add]
    · intro hz
      rw [add_add_add_comm,h.2 hz,ih.2 hz,mul_add (n i : 𝔹)
        (P.signs (left i) + P.signs (right i))]

end Point

/-- In the sextic chart the sum is taken on degree-zero divisors.
In the quintic chart, subtracting the pole gives the five coefficient factors. -/
structure Divisor (I : Pairs) (n : Fin 3 → ℕ) (c : RootData) (a : 𝔹) where
  terms : List (Point I n c a)
  pole : Bool
  single : pole = true → 2 ∉ I
  even : pole = false → Point.degree terms = 0

namespace Divisor

variable (D : Divisor I n c a)

def correction : Word :=
  fun k => if D.pole = true ∧ k ≠ 5 then Point.degree D.terms * a else 0

theorem correction_weight : ∑ k, D.correction k = Point.degree D.terms * a := by
  cases hp : D.pole
  · simp [correction,hp,D.even hp]
  · simp [correction,hp,Fin.sum_univ_succ]
    grind

theorem correction_pair {i : Fin 3} (hi : i ∈ I) : D.correction (left i) = D.correction (right i) := by
  cases hp : D.pole
  · simp [correction,hp]
  · have hi' : i ≠ 2 := fun e => D.single hp (e ▸ hi)
    fin_cases i <;> simp [correction,left,right] at *

def unitWord : EvenWords :=
  ⟨(D.terms.map Point.signs).sum + D.correction, by
    rw [mem_ker]
    change (∑ k, ((D.terms.map Point.signs).sum + D.correction) k) = 0
    simp only [Pi.add_apply,Finset.sum_add_distrib,Point.total_weight,correction_weight,
      CharTwo.add_self_eq_zero]⟩

def image : H := (cut (D.terms.map Point.valWord).sum,cut D.unitWord)

theorem test {i : Fin 3} (hi : i ∈ I) :
    weil (b i) (cut D.unitWord) =
      (D.terms.map Point.signs).sum (left i) + (D.terms.map Point.signs).sum (right i) := by
  rw [pair_test]
  simp only [unitWord,Pi.add_apply,D.correction_pair hi]
  grind

theorem in_space {a z : 𝔹} (D : Divisor I n c (a+z)) (hn : ∀ i ∈ I, 0 < n i) :
    D.image ∈ unitL (depthBits I n) I (splitting c a) z := by
  rw [image,unit_equations I _ _ z (supported_depth I n)]
  refine ⟨_,Point.total_supported D.terms,(Point.total_valuation D.terms).symm,?_⟩
  intro i hi
  have h := Point.total_transfer D.terms hn hi
  have he : splitting c (a+z) i = splitting c a i + z := by unfold splitting; abel
  rw [he] at h
  simpa only [D.test hi,depthBits,ite_eq_left hi] using h

end Divisor

/-- The linear envelope of the admissible local signatures and branch classes. -/
def envelope (I : Pairs) (n : Fin 3 → ℕ) (c : RootData) (a : 𝔹) : Submodule 𝔹 H :=
  Submodule.span 𝔹 (Set.range (torsion (depthBits I n) c 0 a) ∪
    Set.range (Divisor.image (I := I) (n := n) (c := c) (a := a)))

theorem envelope_le {ε : 𝔹} (hc : reversed c ε) (h : ∀ i ∈ I, collision c i)
    (hn : ∀ i ∈ I, 0 < n i) (a z : 𝔹) :
    envelope I n c (a+z) ≤ unitL (depthBits I n) I (splitting c a) z := by
  apply Submodule.span_le.mpr
  rintro _ (⟨x,rfl⟩|⟨D,rfl⟩)
  · exact unit_torsion (supported_depth I n) hc h a z x
  · exact D.in_space hn

theorem unit_full {ε : 𝔹} (hc : reversed c ε) (h : ∀ i ∈ I, collision c i)
    (hn : ∀ i ∈ I, 0 < n i) (a z : 𝔹) (L : Submodule 𝔹 H)
    (generated : L ≤ envelope I n c (a+z)) (hd : finrank 𝔹 L = 4) :
    L = unitL (depthBits I n) I (splitting c a) z :=
  Submodule.eq_of_le_of_finrank_eq (generated.trans (envelope_le hc h hn a z))
    (hd.trans (unit_dimension _ _).symm)

end TwistCompatibility.Genus2.Local.Star

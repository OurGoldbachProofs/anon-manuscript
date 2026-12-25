import TwistCompatibility.Elliptic.Types

noncomputable section
namespace TwistCompatibility.Elliptic.Normalized
open Boundary (F outer colC)
open Restoration

def oddPart (x : ℕ) := (x.primeFactorsList.filter (· != 2)).prod

def tail (n : ℕ) := if n < 6 then n else 6 + n % 2

theorem tail_valid (n : ℕ) (hn : 0 < n) : 0 < tail n ∧ tail n ≤ 7 ∧
    tail n % 2 = n % 2 ∧ (6 ≤ n → 6 ≤ tail n) := by
  unfold tail
  split <;> omega

theorem outer_product (l : List ℕ) (h : ∀ p ∈ l, p % 8 = 1 ∨ p % 8 = 7) :
    l.prod % 8 = 1 ∨ l.prod % 8 = 7 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons,Nat.mul_mod]
    rcases h a (by simp) with ha|ha <;>
      rcases ih (fun p hp => h p (by simp [hp])) with he|he <;> rw [ha,he] <;> decide

theorem part_odd (n : ℕ) : Odd (oddPart n) := by
  suffices ∀ l : List ℕ, (∀ p ∈ l, Odd p) → Odd l.prod from
    this _ fun p hp => by
      obtain ⟨hm,hn⟩ := List.mem_filter.mp hp
      exact Nat.odd_iff.mpr ((Nat.prime_of_mem_primeFactorsList hm).eq_two_or_odd.resolve_left
        (by simpa using hn))
  intro l
  induction l with
  | nil => exact fun _ => odd_one
  | cons a l ih =>
    intro h
    exact (h a (by simp)).mul (ih (fun p hp => h p (by simp [hp])))

def charUnit (p : ℕ) (x : ℤ) : F :=
  Redei.symbol (x / ((p:ℤ) ^ x.natAbs.factorization p)) p

/-- Positive root distances after an optional fixed sign twist.
The odd common content is squarefree. The more divisible root is H. -/
structure Curve where
  H : ℕ
  K : ℕ
  Hpos : H ≠ 0
  Kpos : K ≠ 0
  distinct : H ≠ K
  primitive : Squarefree (Nat.gcd H K)
  deeper : K.factorization 2 < H.factorization 2
  neg : Bool

namespace Curve
variable (E : Curve)

def places := (E.H.primeFactors ∪ E.K.primeFactors ∪
    ((E.H : ℤ) - E.K).natAbs.primeFactors).erase 2

def p : Fin E.places.card ↪ ℕ :=
  E.places.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem prime (q : ℕ) (hq : q ∈ E.places) : q.Prime ∧ q ≠ 2 := by
  obtain ⟨hn,hp⟩ := Finset.mem_erase.mp hq
  refine ⟨?_,hn⟩
  simp only [Finset.mem_union] at hp
  rcases hp with (h|h)|h <;> exact (Nat.mem_primeFactors.mp h).1

theorem prime_index (i : Fin E.places.card) : (E.p i).Prime ∧ E.p i ≠ 2 :=
  E.prime _ (E.places.equivFin.symm i).property

def depth (q : ℕ) := E.H.factorization q
def other (q : ℕ) := E.K.factorization q
def gap (q : ℕ) := ((E.H : ℤ)-E.K).natAbs.factorization q

def ν := E.other 2 % 2
def t := tail (E.depth 2 - E.other 2)
def u := oddPart E.H * oddPart E.K % 8

def profile : Fin 112 :=
  ⟨56*E.ν + 8*(E.t-1) + 2*(E.u/2) + (if E.H < E.K then 1 else 0),by
    have ht := (tail_valid _ (Nat.sub_pos_of_lt E.deeper)).2.1
    unfold t depth other ν u
    split <;> omega⟩

def shift : Label :=
  ⟨if E.neg then 4 + (7-oddPart E.K % 8)/2 else (oddPart E.K % 8)/2,by split <;> omega⟩

theorem shifted_unit : Redei.unit E.shift =
    if E.neg then 8 - oddPart E.K % 8 else oddPart E.K % 8 := by
  have ho := Nat.odd_iff.mp (part_odd E.K)
  simp only [Redei.unit,shift]
  split <;> omega

theorem shift_prime (hn : ¬outer E.shift) :
    ∃ i, E.p i ∣ E.K ∧ Redei.two (E.p i) = 1 := by
  by_contra! h
  have he : oddPart E.K % 8 = 1 ∨ oddPart E.K % 8 = 7 := by
    apply outer_product
    intro q hq
    obtain ⟨hm,ho⟩ := List.mem_filter.mp hq
    have hne : q ≠ 2 := by simpa using ho
    have h₁ := Nat.prime_of_mem_primeFactorsList hm
    have h₂ := Nat.dvd_of_mem_primeFactorsList hm
    have hh : q ∈ E.places := Finset.mem_erase.mpr ⟨hne,Finset.mem_union_left _
      (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨h₁,h₂,E.Kpos⟩))⟩
    let i := E.places.equivFin ⟨q,hh⟩
    have hi : E.p i = q := congrArg Subtype.val (E.places.equivFin.symm_apply_apply ⟨q,hh⟩)
    have hnq := h i
    rw [hi] at hnq
    have hq' := hnq h₂
    have ho' := h₁.eq_two_or_odd.resolve_left hne
    unfold Redei.two at hq'
    split at hq' <;> first | contradiction | omega
  apply hn
  simp only [outer,shift]
  split <;> omega

/-- The two values are the colliding displacement and the remaining root
relative to the first of the colliding pair. -/
def positions (q : ℕ) : Order × ℤ × ℤ :=
  if E.depth q > E.other q then (.original,E.H,E.K)
  else if E.other q > E.depth q then (.second,E.K,E.H)
  else (.last,(E.K:ℤ)-E.H,-(E.H:ℤ))

def n (q : ℕ) := max (max (E.depth q) (E.other q)) (E.gap q) - min (E.depth q) (E.other q)

def kind (q : ℕ) : Kind :=
  let b := (E.positions q).2.1
  let c := (E.positions q).2.2
  let γ := charUnit q c
  if q ∣ E.H ∧ q ∣ E.K then
    if E.n q % 2 = 1 then .oddStar (charUnit q b) γ
    else .evenStar (charUnit q b) γ (charUnit q (b-c))
  else .node γ (E.n q % 2 == 0)

def order (q : ℕ) : Order :=
  if q ∣ E.H ∧ q ∣ E.K then (E.positions q).1
  else if q ∣ E.K then .original else if q ∣ E.H then .second else .transposed

theorem collision_order (q : ℕ) (h : q ∣ E.K) (γ : F) (b : Bool)
    (hc : E.kind q = .node γ b) : E.order q = .original := by
  by_cases ha : q ∣ E.H ∧ q ∣ E.K
  · simp only [kind,ite_eq_left ha] at hc
    split at hc <;> contradiction
  rw [order,ite_eq_right ha,ite_eq_left h]

end Curve
end TwistCompatibility.Elliptic.Normalized

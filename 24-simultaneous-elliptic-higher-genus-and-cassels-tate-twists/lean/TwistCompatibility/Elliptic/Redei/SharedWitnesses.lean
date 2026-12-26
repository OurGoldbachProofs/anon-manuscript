import TwistCompatibility.Elliptic.Redei.SharedColumns
import TwistCompatibility.Genus2.Curves.Descent

noncomputable section
namespace TwistCompatibility.Elliptic.Redei.Examples
open Descent (Curve nonsquare sc odd dim isotropic boundaryRows)
open TwistCompatibility.Genus2.Curves (rank nullity nullity_eq)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def pair : ℤ := 17*89
def triple : ℤ := 17*137*937
def starZero : Curve := ⟨2*41*pair,41*pair,[17,89,41]⟩
def starTwo : Curve := ⟨128*41*pair^2,41*pair,[17,89,41,193663]⟩
def nodalTwo : Curve := ⟨128*41*pair,41,[17,89,41,193663]⟩
def nodalThree : Curve := ⟨8*41*triple,41,[17,137,937,41,17458183]⟩

theorem new_prime :
    128 * 17 * 89 - 1 = 193663 ∧ Nat.Prime 193663 ∧
    jacobiSym 17 193663 = 1 ∧ jacobiSym 89 193663 = 1 ∧ jacobiSym 41 193663 = 1 ∧
    jacobiSym 193663 41 = 1 ∧ jacobiSym (128 * 17 * 89) 41 = 1 := by norm_num

theorem square_of_symbol {p : ℕ} (hp : p.Prime) {x : ℤ} (h : jacobiSym x p = 1) :
    IsSquare (x : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  by_contra hn
  have he := ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr hn
  omega

theorem square_certificates :
    IsSquare (17 : ZMod 193663) ∧ IsSquare (89 : ZMod 193663) ∧
    IsSquare (41 : ZMod 193663) ∧ 8*17*137*937 - 1 = 17458183 ∧ Nat.Prime 17458183 ∧
    IsSquare (17 : ZMod 17458183) ∧ IsSquare (137 : ZMod 17458183) ∧
    IsSquare (937 : ZMod 17458183) := by
  obtain ⟨_,h,a,b,c,_⟩ := new_prime
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,k⟩ := prime_factors
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,r,s,t⟩ := jacobi_values
  refine ⟨?_,?_,?_,by decide,k,?_,?_,?_⟩
  · exact_mod_cast square_of_symbol h a
  · exact_mod_cast square_of_symbol h b
  · exact_mod_cast square_of_symbol h c
  · exact_mod_cast square_of_symbol k r
  · exact_mod_cast square_of_symbol k s
  · exact_mod_cast square_of_symbol k t

theorem pair_support : oddPlaces pair = {17,89} := by
  change ((17*89:ℕ).primeFactors.erase 2) = _
  rw [Nat.primeFactors_mul (by decide) (by decide),(by decide : Nat.Prime 17).primeFactors,
    (by decide : Nat.Prime 89).primeFactors]
  decide

theorem triple_support : oddPlaces triple = {17,137,937} := by
  change ((17*137*937:ℕ).primeFactors.erase 2) = _
  rw [Nat.primeFactors_mul (by decide) (by decide),Nat.primeFactors_mul (by decide) (by decide),
    (by decide : Nat.Prime 17).primeFactors,(by decide : Nat.Prime 137).primeFactors,
    (by decide : Nat.Prime 937).primeFactors]
  decide

def Split (D : ℤ) : Prop :=
  residue D = 1 ∧ splitSupport (oldPrime D)

theorem split_of_list {D : ℤ} (S : Finset ℕ) (hs : oddPlaces D = S) (hr : residue D = 1)
    (hh : ∀ p ∈ S, p%8 = 1 ∧ ∀ q ∈ S, p ≠ q → symbol (star p) q = 0) : Split D := by
  have ht (i : Place D) : oldPrime D i ∈ S := hs ▸ i.property
  exact ⟨hr,fun i => (hh _ (ht i)).1,fun i j hn =>
    (hh _ (ht i)).2 _ (ht j) (fun h => hn (Subtype.ext h))⟩

theorem pair_split : Split pair := by
  apply split_of_list _ pair_support (by decide)
  simp only [Finset.mem_insert,Finset.mem_singleton]
  intro p hp
  rcases hp with rfl|rfl <;> norm_num [symbol,star]

theorem triple_split : Split triple := by
  apply split_of_list _ triple_support (by decide)
  simp only [Finset.mem_insert,Finset.mem_singleton]
  intro p hp
  rcases hp with rfl|rfl|rfl <;> constructor
  all_goals first | decide | (intro q hq; rcases hq with rfl|rfl|rfl <;> norm_num [symbol,star])

/-- Use a certified nonsquare for the additional private prime. -/
def representative (p : ℕ) : ℤ := if p = 193663 then 3 else nonsquare p

def equations (c : Curve) (l : Label) (z : ℕ → Bit) :=
  boundaryRows c l.val ++ c.ps.flatMap fun p =>
    let t := if z p = 1 then representative p else 1
    (odd p (t*c.H) (t*c.K)).map (Descent.project c p)

def bits (x y : Bit) (p : ℕ) :=
  if p = 41 then x else if p = 193663 ∨ p = 17458183 then y else (1 : Bit)

def check (c : Curve) : Bool :=
  (c.ps.all fun p => sc p (representative p) == 1 &&
    [1,representative p].all fun t => isotropic p (odd p (t*c.H) (t*c.K))) &&
  ([1,3,5,7] : List ℤ).all (fun u => isotropic 2 (Descent.dyadic (u*c.H) (u*c.K))) &&
  (List.finRange 8).all fun l => ([0,1] : List Bit).all fun x =>
    ([0,1] : List Bit).all fun y =>
      let r := equations c l (bits x y)
      r.all (· < 2^(dim c)) && rank r + 2 ≤ dim c

theorem checked : check starZero = true ∧ check starTwo = true ∧
    check nodalTwo = true ∧ check nodalThree = true := by decide +kernel


theorem free_choices {c : Curve} (hc : check c = true) (l : Label) (x y : Bit) :
    2 ≤ nullity (dim c) (equations c l (bits x y)) := by
  have h := hc
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  have he : ∀ t : Bit, t ∈ [0,1] := by decide
  obtain ⟨h₁,h₂⟩ := h.2 l (List.mem_finRange _) x (he x) y (he y)
  rw [nullity,← nullity_eq _ _ h₁]
  omega

theorem obstruction {c : Curve} {D : ℤ} (hc : check c = true) (hs : Split D)
    (k : ℕ) (hk : ∀ p ∈ c.ps, p ∈ oddPlaces D ∨ p = 41 ∨ p = k)
    (h' : k = 193663 ∨ k = 17458183) (ha : 41 ∉ oddPlaces D)
    (hb : 193663 ∉ oddPlaces D) (hd : 17458183 ∉ oddPlaces D)
    {l : Label} {z : ℕ → Bit}
    (hf : full (oldPrime D) (residue D) l (fun i => z i.val)) :
    2 ≤ nullity (dim c) (equations c l z) := by
  rw [hs.1] at hf
  have ht (p : ℕ) (hp : p ∈ c.ps) : z p = bits (z 41) (z k) p := by
    rcases hk p hp with h|rfl|rfl
    · have h₁ : p ≠ 41 := fun e => ha (e ▸ h)
      have h₂ : p ≠ 193663 := fun e => hb (e ▸ h)
      have h₃ : p ≠ 17458183 := fun e => hd (e ▸ h)
      simp only [bits,h₁,h₂,h₃,false_or,↓reduceIte]
      exact forced_bits hs.2 hf ⟨p,h⟩
    · simp [bits]
    · rcases h' with rfl|rfl <;> simp [bits]
  have he : equations c l z = equations c l (bits (z 41) (z k)) := by
    unfold equations
    congr 1
    rw [List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    exact List.map_congr_left (fun p hp => by rw [ht p hp])
  rw [he]
  exact free_choices hc _ _ _

def obstructed (D : ℤ) (c : Curve) : Prop :=
  ∀ l : Label, ∀ z : ℕ → Bit, full (oldPrime D) (residue D) l (fun i => z i.val) →
    2 ≤ nullity (dim c) (equations c l z)

theorem shared_examples :
    obstructed pair starZero ∧ obstructed pair starTwo ∧
    obstructed pair nodalTwo ∧ obstructed triple nodalThree := by
  refine ⟨fun _ _ => obstruction checked.1 pair_split 193663 ?_ (.inl rfl) ?_ ?_ ?_,
    fun _ _ => obstruction checked.2.1 pair_split 193663 ?_ (.inl rfl) ?_ ?_ ?_,
    fun _ _ => obstruction checked.2.2.1 pair_split 193663 ?_ (.inl rfl) ?_ ?_ ?_,
    fun _ _ => obstruction checked.2.2.2 triple_split 17458183 ?_ (.inr rfl) ?_ ?_ ?_⟩
  all_goals first | rw [pair_support] | rw [triple_support]
  all_goals decide +kernel

theorem obstruction_at_primes {D : ℤ} {c : Curve} (he : obstructed D c)
    {l : Label} {q : ℕ} (hp : q.Prime) (ho : q ≠ 2) (hn : q ∉ oddPlaces D)
    (hr : q % 8 = qResidue l) (ha : actual D l q) :
    2 ≤ nullity (dim c) (equations c l (symbol (signed l q))) :=
  he l _ ((actual_iff D l q hp ho hn hr).mp ha)

end TwistCompatibility.Elliptic.Redei.Examples

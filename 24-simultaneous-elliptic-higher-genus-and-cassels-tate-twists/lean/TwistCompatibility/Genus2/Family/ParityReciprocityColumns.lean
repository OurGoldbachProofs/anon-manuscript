import TwistCompatibility.Genus2.Family.ParityCoordinates
import TwistCompatibility.Elliptic.Redei.Arithmetic

noncomputable section
namespace TwistCompatibility.Genus2.Curves.CurveH.Comparison
open TwistCompatibility.Elliptic
local notation "𝔹" => ZMod 2

def unitDigit (z : Fin 2) : 𝔹 := if z.val.testBit 0 then 1 else 0

theorem generator_table : ∀ (a b c e f g h : Fin 2),
    let z : Fin 128 := ⟨a.val+2*b.val+4*c.val+8*e.val+16*f.val+32*g.val+64*h.val,by omega⟩
    generator (.fresh z) 0 = ![unitDigit a,0,0] ∧
    generator (.fresh z) 2 = ![unitDigit b,0,0] ∧
    generator (.fresh z) 3 = ![unitDigit c,0,0] ∧
    generator (.fresh z) 5 = ![unitDigit e,0,0] ∧
    generator (.fresh z) 61 = ![unitDigit g,0,0] := by
  decide +kernel

theorem unit_column {p j : ℕ} (hp : p ≠ 0) (hp' : p ≠ 2) (hj : p ≠ j) :
    column p j = ![unitDigit (symbol p (if j = 0 then -1 else j)),0,0] := by
  unfold column digit columnCode
  simp only [ite_eq_right hp,ite_eq_right hp',ite_eq_right hj]
  generalize symbol p _ = z
  revert z
  decide +kernel

theorem generator_eq (d : ℤ) {p j : ℕ} (hj : j ∈ [0,2,3,5,61]) :
    generator (signature d p) j = column p j := by
  unfold signature
  split_ifs with h0 h2 h3 h5 h11 h61
  all_goals try subst p; rfl
  have T := generator_table (symbol p (-1)) (symbol p 2) (symbol p 3) (symbol p 5)
    (symbol p 11) (symbol p 61) (symbol p (2*(d / p)))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rw [unit_column h0 h2 (by omega)]
  rcases hj with rfl|rfl|rfl|rfl|rfl
  · exact T.1
  · exact T.2.1
  · exact T.2.2.1
  · exact T.2.2.2.1
  · exact T.2.2.2.2

theorem digit_symbol {p : ℕ} {x : ℤ} (hx : x.gcd p = 1) :
    unitDigit (symbol p x) = Redei.symbol x p := by
  rcases jacobiSym.eq_one_or_neg_one hx with h|h <;>
    simp only [symbol,Redei.symbol,h] <;> decide +kernel

theorem epsilon_prime (d : ℤ) {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    epsilon (signature d p) = Redei.minus p := by
  have hz := generator_eq d (p:=p) (j:=0) (by simp)
  rw [unit_column hp.ne_zero h2 hp.ne_zero] at hz
  have he : epsilon (signature d p) = unitDigit (symbol p (-1)) := by
    unfold signature at hz ⊢
    split_ifs at hz ⊢ <;> try contradiction
    all_goals try subst p; norm_num [epsilon,unitDigit,symbol]
    exact congrFun hz 0
  rw [he,digit_symbol (by simp),Redei.symbol_minus (hp.odd_of_ne_two h2)]

theorem column_two_prime {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    column 2 p = ![Redei.minus p,Redei.minus p + Redei.two p,0] := by
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  have hr : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  unfold column digit columnCode
  simp only [ite_eq_right (by decide : (2:ℕ) ≠ 0),↓reduceIte,ite_eq_right hp.ne_zero,ite_eq_right h2,
    twoIndex, Redei.minus,Redei.two]
  rw [show p%4=p%8%4 by omega,show ((p:ℤ)%8).toNat=p%8 by omega]
  rcases hr with h|h|h|h <;> rw [h] <;> decide +kernel

end TwistCompatibility.Genus2.Curves.CurveH.Comparison

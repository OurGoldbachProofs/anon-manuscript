import TwistCompatibility.Elliptic.Five
import TwistCompatibility.Elliptic.Redei.Primes

noncomputable section
namespace TwistCompatibility.Elliptic.Normalized
open TwistCompatibility.Upstream.Graph (Data pair)
open Boundary (Pair F colC)
open Restoration

def shear : Pair ≃ₗ[F] Pair := LinearEquiv.ofInvolutive
  ({ toFun := fun x => ![x 0,x 0 + x 1]
     map_add' := by intros; ext i; fin_cases i <;> simp; ring
     map_smul' := by intros; ext i; fin_cases i <;> simp [mul_add] } : Pair →ₗ[F] Pair)
  (by intro v; ext i; fin_cases i <;> simp; grind)

def swap : Pair ≃ₗ[F] Pair := LinearEquiv.ofInvolutive
  ({ toFun := fun x => ![x 1,x 0]
     map_add' := by intros; ext i; fin_cases i <;> simp
     map_smul' := by intros; ext i; fin_cases i <;> simp } : Pair →ₗ[F] Pair)
  (by intro v; ext i; fin_cases i <;> rfl)

/-- Changes of the two coordinates induced by root permutations. -/
inductive Order where
  | original | second | last | transposed
  deriving DecidableEq

def basis : Order → Pair ≃ₗ[F] Pair
  | .original => LinearEquiv.refl _ _
  | .second => shear
  | .last => swap.trans shear
  | .transposed => swap

theorem symplectic (o : Order) (v w : Pair) : pair (basis o v) (basis o w) = pair v w := by
  cases o
  · rfl
  · change pair ![v 0,v 0 + v 1] ![w 0,w 0 + w 1] = _
    simp [pair]
    grind
  · change pair ![v 1,v 1 + v 0] ![w 1,w 1 + w 0] = _
    simp [pair]
    grind

  · change pair ![v 1,v 0] ![w 1,w 0] = _
    simp [pair,add_comm]

/-- For even collision depth the two torsion columns occur in reverse order. -/
def starMatrix (e β γ δ : F) : Pair →ₗ[F] Pair :=
  (!![β,β+γ; β+δ,β+e] : Matrix (Fin 2) (Fin 2) F).mulVecLin

theorem star_isotropic (e β γ δ : F) (v w : Pair) :
    hilbert e (v,starMatrix e β γ δ v) (w,starMatrix e β γ δ w) = 0 := by
  simp [hilbert,pair,starMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  grind

inductive Kind where
  | oddStar (β γ : F)
  | evenStar (β γ δ : F)
  | node (γ : F) (even : Bool)

namespace Kind
def isActive : Kind → Bool
  | .oddStar .. => true
  | _ => false

def s : Kind → F
  | .oddStar β γ => β+γ
  | _ => 0

def flip (e : F) : Kind → F
  | .oddStar β _ => β
  | .node γ true => 1 + γ + e
  | _ => 0

def rule (e : F) : Kind → F → Rule e
  | .oddStar β γ => graph (β+γ) e
  | .evenStar β γ δ => additive (starMatrix e β γ δ) (star_isotropic e β γ δ)
  | .node γ even => multiplicative e (if even then 1 else γ + e) even

theorem exchange (e : F) (c : Kind) (h : c.isActive = false) :
    Exchange (rule e c) := by
  cases c with
  | oddStar => contradiction
  | evenStar => exact additive_exchange _ (star_isotropic _ _ _ _)
  | node => exact multiplicative_exchange _ _ _

theorem reject (e : F) (c : Kind) (o : Order)
    (h : c.isActive = false) (ho : ∀ t b, c = node t b → o = .original) :
    ∃ b, (rule e c b).test (0,basis o (colC 36)) ≠ 0 := by
  cases c with
  | oddStar => contradiction
  | evenStar =>
    refine ⟨0,additive_reject _ (star_isotropic _ _ _ _) _ ?_⟩
    rw [ne_eq,(basis o).map_eq_zero_iff]
    decide +kernel
  | node γ b =>
    rw [ho γ b rfl]
    exact ⟨1,multiplicative_reject _ _ _ _ (show colC 36 1 ≠ 0 by decide +kernel)⟩
end Kind

def interaction (p q : ℕ) : F := if p = q then 0 else Redei.symbol q p

theorem interaction_eq {p q : ℕ} (hp : p.Prime ∧ p ≠ 2) (hq : q.Prime ∧ q ≠ 2)
    (hn : p ≠ q) :
    interaction p q + interaction q p = Redei.minus p * Redei.minus q := by
  let : Fact p.Prime := ⟨hp.1⟩
  let : Fact q.Prime := ⟨hq.1⟩
  have hr := (Redei.star_reciprocity hp.2 hq.2).symm.trans
    (Redei.star_symbol hq.2 hp.2 hn.symm)
  simp only [interaction,ite_eq_right hn,ite_eq_right hn.symm,hr]
  grind

def data {k : ℕ} (p : Fin k ↪ ℕ) (hp : ∀ i, (p i).Prime ∧ p i ≠ 2)
    (c : Fin k → Kind) (o : Fin k → Order) : Data F k where
  e i := Redei.minus (p i)
  s i := (c i).s
  C i := basis (o i)
  line := ![1,0]
  W := Matrix.of fun i j => interaction (p i) (p j)
  symp i := symplectic (o i)
  reciprocity i j := by
    by_cases h : i = j
    · subst j
      simp [interaction,Redei.minus]
      split <;> decide +kernel
    rw [ite_eq_right h,add_zero]
    exact interaction_eq (hp i) (hp j) (fun e => h (p.injective e))

end TwistCompatibility.Elliptic.Normalized

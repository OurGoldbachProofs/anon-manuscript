import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LegendreSqueeze

/-- J, K, L count short pairs, triples and quadruples. R bounds the
    permitted value, and vanishes for unsplit inputs. -/
def Shape (s J K L R : ℝ) : Prop :=
  (s=1 ∧ J=0 ∧ K=0 ∧ L=0) ∨
  (s=2 ∧ J≤1 ∧ K=0 ∧ L=0) ∨
  (s=3 ∧ J≤3 ∧ L=0 ∧ (J=0 ∨ K=1)) ∨
  (s=4 ∧ ((J≤3 ∧ K=0 ∧ L=0) ∨ (J=6 ∧ K=4 ∧ L=1))) ∨
  (s=5 ∧ L=0 ∧ J+K+R=10) ∨
  (s=6 ∧ J+L≤15 ∧ 10≤K+R) ∨
  (s=7 ∧ J≤21 ∧ 35≤2*K ∧ K+L≤35) ∨
  (s=8 ∧ J≤28 ∧ 28≤K ∧ L≤35) ∨
  (s=9 ∧ J≤36 ∧ 42≤K ∧ L≤126) ∨
  (s=10 ∧ J≤45 ∧ 60≤K ∧ L≤210) ∨
  (s=11 ∧ J≤55 ∧ 165≤2*K ∧ L≤330)

/-- The five-point fee is affine on each clipped box. This contract
    takes vertex values and a convex representation of its value. -/
structure FeeWitness (fee bound : ℝ) where
  count : ℕ
  weight : Fin count → ℝ
  cost : Fin count → ℝ
  pos : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = 1
  price : ∀ i, bound ≤ cost i
  cover : ∑ i, weight i * cost i ≤ fee

theorem feeLower {fee bound : ℝ} (h : FeeWitness fee bound) : bound ≤ fee := by
  calc
    bound = ∑ i, h.weight i * bound := by rw [← Finset.sum_mul,h.total,one_mul]
    _ ≤ ∑ i, h.weight i * h.cost i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h.price i) (h.pos i)
    _ ≤ fee := h.cover

theorem pointwise {s J K L R fee : ℝ} (shape : Shape s J K L R)
    (hr : 0 ≤ R) (hk : 0 ≤ K) (hl : 0 ≤ L) (hf : 0 ≤ fee)
    (five : s=5 → K+R<3 → FeeWitness fee (6-2*(K+R))) :
    1-s+J-K+L/9-fee ≤ R := by
  have h : s=5 → 6-2*(K+R) ≤ fee := by
    intro hs
    by_cases small : K+R<3
    · exact feeLower (five hs small)
    · linarith
  rcases shape with c|c|c|c|c|c|c|c|c|c|c
  · rcases c with ⟨_,_,_,_⟩; linarith
  · rcases c with ⟨_,_,_,_⟩; linarith
  · rcases c with ⟨_,_,_,_|_⟩ <;> linarith
  · rcases c with ⟨_,⟨_,_,_⟩|⟨_,_,_⟩⟩ <;> linarith
  · rcases c with ⟨hs,_,_⟩; linarith [h hs]
  all_goals (rcases c with ⟨_,_,_⟩; linarith)

/-- A prime leg of a balanced split is counted separately. -/
theorem primeLeg {s J K L fee : ℝ}
    (h : (s=0 ∧ J=0 ∧ K=0 ∧ L=0) ∨ (s=2 ∧ J=0 ∧ K=0 ∧ L=0) ∨
         (s=3 ∧ J=3 ∧ K=0 ∧ L=0) ∨ (s=4 ∧ J=6 ∧ K=4 ∧ L=0) ∨
         (s=5 ∧ J=10 ∧ K=10 ∧ L=5))
    (hf : 0 ≤ fee) : 1-s+J-K+L/9-fee ≤ 1 := by
  rcases h with ⟨_,_,_,_⟩|⟨_,_,_,_⟩|⟨_,_,_,_⟩|⟨_,_,_,_⟩|⟨_,_,_,_⟩ <;> linarith

theorem upperFive {J K R fee : ℝ} (hr : 1 ≤ R) (hk : 0 ≤ K)
    (partition : J+K+R=10) (hf : 0 ≤ fee) : 1-5+J-K-fee ≤ 5*R := by
  linarith

theorem simplexCredit :
    (2:ℚ) * (10/11-4*(2/11))^4 /
      (9*24^2*((10/11)/4)^4*(2-4*(2/11))) = 44/354375 := by norm_num

theorem sharpened {loss debit : ℝ} (hl : loss ≤ 99016/100000)
    (hd : debit ≤ 976/100000) :
    1/5000 < 1-loss-debit+44/354375 := by linarith

end LegendreSqueeze

#print axioms LegendreSqueeze.feeLower
#print axioms LegendreSqueeze.pointwise
#print axioms LegendreSqueeze.primeLeg
#print axioms LegendreSqueeze.upperFive
#print axioms LegendreSqueeze.simplexCredit
#print axioms LegendreSqueeze.sharpened
